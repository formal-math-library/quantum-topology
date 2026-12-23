/-
Presentations of a web lying over another.
-/
import Canon.Lemmas.SLnSkein.Union
import Canon.Lemmas.Skein.SLnCounit.FramedDrawings
import Canon.Lemmas.Skein.SLnCounit.NetPart
import Canon.Lemmas.Skein.SLnTriangle.EndWord

/-!
# Presentations of a web lying over another

Circles and edges among those of a web span a part of its net.  When a web lies over another and
their ends on the wall have different heights, the circles and edges of the two together present
their union, and the nets of the two are complementary parts of the net of the union.

## Main results

* `Skein.SLnCounit.Net.Fits.exists_part`: some of the circles and edges span a part.
* `Skein.SLnCounit.Net.Part.cover_of_isCompl`: complementary circles and edges give a cover.
* `Skein.SLnCounit.exists_stacked_presentations`: the presentation of a stack.
-/

open scoped Manifold ContDiff
open Set SLnSkein

noncomputable section

namespace Skein.SLnCounit

open SLnTriangle

variable {n : ℕ} [NeZero n] {N N' M : Net n}

/-- A vertex of a net has a leg. -/
theorem Net.exists_leg (N : Net n) (v : Fin N.vertices) : ∃ x, N.attach x = .inr v :=
  nonempty_of_ncard_ne_zero ((N.card_legs v).trans_ne (NeZero.ne n))

/-- **Some of the edges of a web span a part of its net.** -/
theorem Net.Fits.exists_part {e : Fin M.edges → ℝ → HalfPlaneTangent}
    {e' : Fin N.edges → ℝ → HalfPlaneTangent} (hM : M.Fits e) (hN : N.Fits e')
    (f : Fin N.loops ↪ Fin M.loops) (g : Fin N.edges ↪ Fin M.edges) (hg : ∀ j, e (g j) = e' j) :
    ∃ ι : N.Part M, ι.loops = f ∧ ι.edges = g := by
  have hend : ∀ x : Fin N.edges × Bool, endFrame e (g x.1, x.2) = endFrame e' x := fun x =>
    congrFun (hg x.1) _
  choose leg hleg using N.exists_leg
  have hv : ∀ v, ∃ w, M.attach (g (leg v).1, (leg v).2) = .inr w := fun v => by
    cases h : M.attach (g (leg v).1, (leg v).2) with
    | inl i =>
      have hb := hM.mem_boundary _ i h
      rw [hend] at hb
      exact absurd hb ((mem_interior_halfPlane_iff _).1 (hN.mem_interior _ v (hleg v)))
    | inr w => exact ⟨w, rfl⟩
  have he : ∀ i, ∃ l, M.attach (g (N.freeEnd i).1, (N.freeEnd i).2) = .inl l := fun i => by
    cases h : M.attach (g (N.freeEnd i).1, (N.freeEnd i).2) with
    | inl l => exact ⟨l, rfl⟩
    | inr w =>
      have hi := hM.mem_interior _ w h
      rw [hend] at hi
      exact absurd (hN.mem_boundary _ i ((N.attach_eq_inl _ _).2 rfl))
        ((mem_interior_halfPlane_iff _).1 hi)
  choose ψ hψ using hv
  choose φ hφ using he
  have hψi : Function.Injective ψ := fun v v' h => by
    have h' := (hM.vertex_iff _ (g (leg v').1, (leg v').2) _ (hψ v)).1 (h ▸ hψ v')
    rw [hend, hend] at h'
    exact Sum.inr_injective (((hN.vertex_iff _ _ v (hleg v)).2 h').symm.trans (hleg v'))
  have hφm : StrictMono φ := fun i i' hii => by
    refine hM.strictMono_height.lt_iff_lt.1 ?_
    show (endFrame e _).proj.2 < (endFrame e _).proj.2
    rw [(M.attach_eq_inl _ _).1 (hφ i), (M.attach_eq_inl _ _).1 (hφ i'), hend, hend]
    exact hN.strictMono_height hii
  refine ⟨⟨f, g, ⟨ψ, hψi⟩, OrderEmbedding.ofStrictMono φ hφm, fun x => ?_⟩, rfl, rfl⟩
  cases h : N.attach x with
  | inl i =>
    obtain rfl := (N.attach_eq_inl x i).1 h
    exact hφ i
  | inr v =>
    refine (hM.vertex_iff (g (leg v).1, (leg v).2) _ _ (hψ v)).2 ?_
    rw [hend, hend]
    exact (hN.vertex_iff _ _ v (hleg v)).1 h

/-- **Two parts with complementary loops and edges make up the whole.** -/
theorem Net.Part.cover_of_isCompl {ι : N.Part M} {κ : N'.Part M}
    (hl : IsCompl (range ι.loops) (range κ.loops))
    (he : IsCompl (range ι.edges) (range κ.edges)) : ι.Cover κ := by
  have hmem : ∀ j : Fin M.edges, j ∈ range ι.edges ∨ j ∈ range κ.edges := fun j =>
    (eq_univ_iff_forall.1 he.sup_eq_top j : j ∈ range ι.edges ∪ range κ.edges)
  refine ⟨hl, he, ⟨disjoint_left.2 ?_, codisjoint_iff.2 (eq_univ_of_forall fun w => ?_)⟩,
    ⟨disjoint_left.2 ?_, codisjoint_iff.2 (eq_univ_of_forall fun l => ?_)⟩⟩
  · rintro _ ⟨v, rfl⟩ ⟨v', hv'⟩
    obtain ⟨x, hx⟩ := N.exists_leg v
    have hy := (ι.attach_inr_iff x v).2 hx
    rw [← hv'] at hy
    obtain ⟨x', -, hx'⟩ := κ.mem_range_of_attach hy
    exact disjoint_left.1 he.disjoint ⟨x.1, rfl⟩ ⟨x'.1, congrArg Prod.fst hx'⟩
  · obtain ⟨⟨j, b⟩, hy⟩ := M.exists_leg w
    rcases hmem j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [ι.attach_eq (k, b)] at hy
      cases h : N.attach (k, b) with
      | inl i => simp [h] at hy
      | inr v => exact Or.inl ⟨v, by simpa [h] using hy⟩
    · rw [κ.attach_eq (k, b)] at hy
      cases h : N'.attach (k, b) with
      | inl i => simp [h] at hy
      | inr v => exact Or.inr ⟨v, by simpa [h] using hy⟩
  · rintro _ ⟨i, rfl⟩ ⟨i', hi'⟩
    have h := congrArg (fun l => (M.freeEnd l).1) hi'
    simp only [ι.freeEnd_eq, κ.freeEnd_eq] at h
    exact disjoint_left.1 he.disjoint ⟨_, rfl⟩ ⟨_, h⟩
  · obtain ⟨⟨j, b⟩, hy⟩ : ∃ y, M.attach y = .inl l := ⟨_, (M.attach_eq_inl _ l).2 rfl⟩
    rcases hmem j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [ι.attach_eq (k, b)] at hy
      cases h : N.attach (k, b) with
      | inl i => exact Or.inl ⟨i, by simpa [h] using hy⟩
      | inr v => simp [h] at hy
    · rw [κ.attach_eq (k, b)] at hy
      cases h : N'.attach (k, b) with
      | inl i => exact Or.inr ⟨i, by simpa [h] using hy⟩
      | inr v => simp [h] at hy

omit [NeZero n] in
/-- The reading of some of the circles and edges is the restricted reading. -/
theorem Net.Part.reads_pull (ι : N.Part M) {γ : Reading M}
    {c : Fin M.loops → ℝ → HalfPlaneTangent} {e : Fin M.edges → ℝ → HalfPlaneTangent}
    (hr : γ.Reads c e)
    {c' : Fin N.loops → ℝ → HalfPlaneTangent} {e' : Fin N.edges → ℝ → HalfPlaneTangent}
    (hf : ∀ i, c (ι.loops i) = c' i) (hg : ∀ j, e (ι.edges j) = e' j) :
    (ι.pull γ).Reads c' e' where
  loop_eq i t := by rw [← hf]; exact hr.loop_eq _ t
  loopVel_eq i t := by rw [← hf]; exact hr.loopVel_eq _ t
  loopFraming_eq i t := by rw [← hf]; exact hr.loopFraming_eq _ t
  edge_eq j t ht := by rw [← hg]; exact hr.edge_eq _ t ht
  edgeVel_eq j t ht := by rw [← hg]; exact hr.edgeVel_eq _ t ht
  edgeFraming_eq j t ht := by rw [← hg]; exact hr.edgeFraming_eq _ t ht

/-- A reading of circles and edges of a web presents it with any states. -/
theorem Reading.Reads.exists_presents {γ : Reading N} {c : Fin N.loops → ℝ → HalfPlaneTangent}
    {e : Fin N.edges → ℝ → HalfPlaneTangent} (hr : γ.Reads c e) (hp : IsWebParam n c e)
    (hN : N.Fits e) {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (hf : W.frames = webFrames c e) (hv : W.vertices = webVertices e) (σ : Fin N.ends → Fin n) :
    ∃ W₁ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n,
      W₁.frames = W.frames ∧ W₁.vertices = W.vertices ∧ γ.Presents σ W₁ := by
  let s : Fin N.edges → Bool → Fin n := fun j b => (N.attach (j, b)).elim σ fun _ => 0
  refine ⟨⟨W.frames, W.vertices, webStates e s, _, _, c, e, s, hp, hf, hv, rfl⟩, rfl, rfl,
    c, e, s, hp, hf, hv, rfl, hN, hr, fun i => ?_⟩
  simp only [s, Prod.mk.eta, (N.attach_eq_inl (N.freeEnd i) i).2 rfl, Sum.elim_inl]

/-- The ranges of the two injections into a sum are complementary. -/
theorem isCompl_range_castAdd_natAdd (a b : ℕ) :
    IsCompl (range (Fin.castAddEmb b : Fin a ↪ Fin (a + b))) (range (Fin.natAddEmb a)) := by
  refine ⟨disjoint_left.2 ?_, codisjoint_iff.2 (eq_univ_of_forall fun i => ?_)⟩
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have h := congrArg Fin.val hy
    simp at h
    omega
  · induction i using Fin.addCases with
    | left x => exact Or.inl ⟨x, rfl⟩
    | right y => exact Or.inr ⟨y, rfl⟩

/-- **The presentation of a stack.**  When `U` lies over `U'` and of an end of `U'` and one of
`U` either the lower web has the lower end or both its height and its place along the wall are
greater, the union is presented by a reading of which complementary parts present the two, the
first over the second, with the end points in these places. -/
theorem exists_stacked_presentations
    {W U U' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (hWf : W.frames = U.frames ∪ U'.frames) (hWv : W.vertices = U.vertices ∪ U'.vertices)
    (habove : ∀ z ∈ U.carrier, ∀ z' ∈ U'.carrier, z.1 = z'.1 → z'.2 < z.2)
    {L L' : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)} (hL : IsEndWord U L) (hL' : IsEndWord U' L')
    (hband : ∀ p ∈ L.leaves, ∀ p' ∈ L'.leaves,
      p'.1.2 < p.1.2 ∨ (p.1.2 < p'.1.2 ∧ p.1.1.1 1 < p'.1.1.1 1)) :
    ∃ (N N' M : Net n) (ι : N.Part M) (κ : N'.Part M) (γ : Reading M),
      ι.Cover κ ∧
      (∀ σ : Fin M.ends → Fin n, ∃ W₁ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n,
        W₁.frames = W.frames ∧ W₁.vertices = W.vertices ∧ γ.Presents σ W₁) ∧
      (∀ σ : Fin N.ends → Fin n, ∃ W₁ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n,
        W₁.frames = U.frames ∧ W₁.vertices = U.vertices ∧ (ι.pull γ).Presents σ W₁) ∧
      (∀ σ : Fin N'.ends → Fin n, ∃ W₁ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n,
        W₁.frames = U'.frames ∧ W₁.vertices = U'.vertices ∧ (κ.pull γ).Presents σ W₁) ∧
      (∀ z ∈ (ι.pull γ).framedPoints, ∀ z' ∈ (κ.pull γ).framedPoints,
        z.1.2 = z'.1.2 → z'.1.1 < z.1.1) ∧
      ∀ i k, (γ.pos (M.freeEnd (κ.ends k))).1 < (γ.pos (M.freeEnd (ι.ends i))).1 ∨
        (γ.pos (M.freeEnd (ι.ends i))).2.1 < (γ.pos (M.freeEnd (κ.ends k))).2.1 := by
  obtain ⟨a, b, c, e, s, hp, hf, hv, -⟩ := U.exists_param
  obtain ⟨a', b', c', e', s', hp', hf', hv', -⟩ := U'.exists_param
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ _ // _})
  -- the ends of the two webs are listed
  obtain ⟨-, _, _, c₀, e₀, hp₀, hf₀, hl₀⟩ := hL
  obtain ⟨-, _, _, c₀', e₀', hp₀', hf₀', hl₀'⟩ := hL'
  have hband' : ∀ x y, (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      (endFrame e' y).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      (endFrame e' y).proj.2 < (endFrame e x).proj.2 ∨
        ((endFrame e x).proj.2 < (endFrame e' y).proj.2 ∧
          (endFrame e x).proj.1.1 1 < (endFrame e' y).proj.1.1 1) := fun x y hx hy => by
    obtain ⟨x', hx', -⟩ := exists_endFrame_eq hp hp₀ (hf.symm.trans hf₀) hx
    obtain ⟨y', hy', -⟩ := exists_endFrame_eq hp' hp₀' (hf'.symm.trans hf₀') hy
    exact hband ((endFrame e x).proj, !x'.2) ((hl₀ _ _).2 ⟨hx, x', hx', rfl⟩)
      ((endFrame e' y).proj, !y'.2) ((hl₀' _ _).2 ⟨hy, y', hy', rfl⟩)
  -- the web of both
  have hdis : Disjoint (Sigma.fst '' webFrames c e) (Sigma.fst '' webFrames c' e') :=
    disjoint_left.2 fun p hp₁ hp₂ => lt_irrefl p.2
      (habove p (by rw [FramedWeb.carrier, hf]; exact hp₁) p
        (by rw [FramedWeb.carrier, hf']; exact hp₂) rfl)
  have hP : IsWebParam n (Fin.append c c') (Fin.append e e') :=
    hp.append_of_disjoint hp' hdis fun x y hx hy _ =>
      (hband' x y hx hy).elim (fun h => h.ne') fun h => h.1.ne
  obtain ⟨V, E, att, fe, kd, h₁, h₂, h₃, hN⟩ := exists_net_fits hp
  obtain ⟨V', E', att', fe', kd', h₁', h₂', h₃', hN'⟩ := exists_net_fits hp'
  obtain ⟨Vm, Em, attm, fem, kdm, h₁m, h₂m, h₃m, hM⟩ := exists_net_fits hP
  let N : Net n := ⟨a, b, V, E, att, fe, h₁, kd, h₂, h₃⟩
  let N' : Net n := ⟨a', b', V', E', att', fe', h₁', kd', h₂', h₃'⟩
  let M : Net n := ⟨a + a', b + b', Vm, Em, attm, fem, h₁m, kdm, h₂m, h₃m⟩
  obtain ⟨ι, hιl, hιe⟩ := hM.exists_part (M := M) (N := N) hN (Fin.castAddEmb a')
    (Fin.castAddEmb b') fun j => Fin.append_left e e' j
  obtain ⟨κ, hκl, hκe⟩ := hM.exists_part (M := M) (N := N') hN' (Fin.natAddEmb a)
    (Fin.natAddEmb b) fun j => Fin.append_right e e' j
  let γ := readingOf M (Fin.append c c') (Fin.append e e')
  have hι : (ι.pull γ).Reads c e := ι.reads_pull (readingOf_reads M _ _)
    (fun i => by rw [hιl]; exact Fin.append_left c c' i)
    (fun j => by rw [hιe]; exact Fin.append_left e e' j)
  have hκ : (κ.pull γ).Reads c' e' := κ.reads_pull (readingOf_reads M _ _)
    (fun i => by rw [hκl]; exact Fin.append_right c c' i)
    (fun j => by rw [hκe]; exact Fin.append_right e e' j)
  refine ⟨N, N', M, ι, κ, γ, Net.Part.cover_of_isCompl
      (by rw [hιl, hκl]; exact isCompl_range_castAdd_natAdd a a')
      (by rw [hιe, hκe]; exact isCompl_range_castAdd_natAdd b b'),
    fun σ => (readingOf_reads M _ _).exists_presents hP hM
      (by rw [hWf, hf, hf', webFrames_append]) (by rw [hWv, hv, hv', webVertices_append]) σ,
    fun σ => hι.exists_presents hp hN hf hv σ, fun σ => hκ.exists_presents hp' hN' hf' hv' σ,
    ?_, fun i k => ?_⟩
  · intro z hz z' hz' he
    obtain ⟨U₁, hU₁, -, hU₁p⟩ := hι.exists_presents hp hN hf hv fun _ => 0
    obtain ⟨U₁', hU₁', -, hU₁'p⟩ := hκ.exists_presents hp' hN' hf' hv' fun _ => 0
    rw [hU₁p.framedPoints_eq, cubeFrames, hU₁] at hz
    rw [hU₁'p.framedPoints_eq, cubeFrames, hU₁'] at hz'
    obtain ⟨q, hq, rfl⟩ := hz
    obtain ⟨q', hq', rfl⟩ := hz'
    obtain ⟨h1, h0⟩ := Prod.ext_iff.1 he
    refine strictMono_squash (habove q.1 ⟨q, hq, rfl⟩ q'.1 ⟨q', hq', rfl⟩
      (Subtype.ext (PiLp.ext fun i => ?_)))
    fin_cases i
    · exact neg_injective (strictMono_squash.injective h0)
    · exact strictMono_squash.injective h1
  · have hx := hN.mem_boundary (fe i) i ((N.attach_eq_inl _ _).2 rfl)
    have hy := hN'.mem_boundary (fe' k) k ((N'.attach_eq_inl _ _).2 rfl)
    rw [ι.freeEnd_eq, κ.freeEnd_eq]
    show ((κ.pull γ).pos (fe' k)).1 < ((ι.pull γ).pos (fe i)).1 ∨
      ((ι.pull γ).pos (fe i)).2.1 < ((κ.pull γ).pos (fe' k)).2.1
    rw [hι.pos_eq, hκ.pos_eq]
    exact (hband' _ _ hx hy).imp (fun h => strictMono_squash h) fun h => strictMono_squash h.2

end Skein.SLnCounit

end
