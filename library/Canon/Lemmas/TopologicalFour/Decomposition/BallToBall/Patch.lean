/-
The replacement of a map near one of its singular values by a relation.
-/
import Canon.Lemmas.TopologicalFour.Decomposition.BallToBall.Chart

/-!
# The patch at a singular value

Near a singular value `w` the graph of a map `f` of the ball is replaced by a closed relation over
a small neighbourhood `B` of `w`.  In it `w` is regular, and every point which is singular on
either side has a neighbourhood in which the relation is a copy of `f` or of its inverse.

* `TopologicalFour.BallToBall.IsModel`: a copy of `f` inside a relation.
* `TopologicalFour.BallToBall.IsBallMap.exists_patch`: the patch.
-/

open Set Metric Filter
open scoped Topology

noncomputable section

namespace TopologicalFour.BallToBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}

/-- The points of the closed ball over a set of values. -/
abbrev over (f : E → E) (s : Set E) : Set E := closedBall 0 1 ∩ f ⁻¹' s

/-- Inside the relation `Γ` and around its value `y` the pairs are the pairs `(a m, c (f m))` of
the map `f` over the closed ball of centre `z` and radius `r`. -/
structure IsModel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : E → E)
    (Γ : Set (X × Y)) (y : Y) (z : E) (r : ℝ) (a : E → X) (c : E → Y) : Prop where
  pos : 0 < r
  mem_singular : z ∈ singular f
  subset : closedBall z r ⊆ ball 0 1
  continuousOn_a : ContinuousOn a (over f (closedBall z r))
  injOn_a : InjOn a (over f (closedBall z r))
  isOpen_a : IsOpen (a '' over f (ball z r))
  continuousOn_c : ContinuousOn c (closedBall z r)
  injOn_c : InjOn c (closedBall z r)
  isOpen_c : IsOpen (c '' ball z r)
  center : c z = y
  mem : ∀ m ∈ over f (closedBall z r), (a m, c (f m)) ∈ Γ
  eq_of_mem : ∀ p ∈ Γ, p.1 ∈ a '' over f (closedBall z r) ∨ p.2 ∈ c '' closedBall z r →
    ∃ m ∈ over f (closedBall z r), p = (a m, c (f m))

theorem IsBallMap.isCompact_over [FiniteDimensional ℝ E] (hf : IsBallMap f) {s : Set E}
    (hs : IsClosed s) : IsCompact (over f s) :=
  (isCompact_closedBall 0 1).of_isClosed_subset
    (hf.continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall hs) inter_subset_left

omit [NormedSpace ℝ E] in
theorem IsBallMap.isOpen_over (hf : IsBallMap f) {s : Set E} (hs : IsOpen s)
    (hs' : s ⊆ ball 0 1) : IsOpen (over f s) := by
  have : over f s = ball 0 1 ∩ f ⁻¹' s := by
    refine Subset.antisymm (fun x hx => ⟨mem_ball_zero_iff.2 ?_, hx.2⟩)
      (inter_subset_inter_left _ ball_subset_closedBall)
    refine (mem_closedBall_zero_iff.1 hx.1).lt_of_ne fun e => ?_
    exact ((mem_ball_zero_iff.1 (hs' hx.2)).ne
      (mem_sphere_zero_iff_norm.1 ((hf.sphere_iff x hx.1).2 (mem_sphere_zero_iff_norm.2 e))))
  rw [this]
  exact (hf.continuousOn.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hs

omit [NormedSpace ℝ E] in
/-- The preimage fibre of a relation at the value of a model. -/
theorem IsModel.fibre_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {Γ : Set (X × Y)} {y : Y} {z : E} {r : ℝ} {a : E → X} {c : E → Y}
    (h : IsModel f Γ y z r a c) : {x | (x, y) ∈ Γ} = a '' over f {z} := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨m, hm, e⟩ := h.eq_of_mem _ hx (Or.inr ⟨z, mem_closedBall_self h.pos.le, h.center⟩)
    obtain ⟨rfl, e2⟩ := Prod.mk.inj e
    refine mem_image_of_mem _ ⟨hm.1, h.injOn_c hm.2 (mem_closedBall_self h.pos.le) ?_⟩
    rw [← e2, h.center]
  · rintro _ ⟨m, ⟨hm, hmz : f m = z⟩, rfl⟩
    have := h.mem m ⟨hm, show f m ∈ _ by rw [hmz]; exact mem_closedBall_self h.pos.le⟩
    rwa [hmz, h.center] at this

/-- Over values which are regular and off the sphere a map of the ball has a continuous
inverse. -/
theorem IsBallMap.inverse [FiniteDimensional ℝ E] (hf : IsBallMap f) {K : Set E}
    (hK : IsClosed K) (hK' : K ⊆ ball 0 1 \ closure (singular f)) :
    ContinuousOn (Function.invFunOn f (closedBall 0 1)) K ∧
      (∀ q ∈ K, Function.invFunOn f (closedBall 0 1) q ∈ closedBall (0 : E) 1 ∧
        f (Function.invFunOn f (closedBall 0 1) q) = q) ∧
      (∀ m ∈ over f K, Function.invFunOn f (closedBall 0 1) (f m) = m) ∧
      ∀ O ⊆ K, IsOpen O → IsOpen (Function.invFunOn f (closedBall 0 1) '' O) := by
  set g := Function.invFunOn f (closedBall (0 : E) 1)
  have h1 : ∀ q ∈ K, g q ∈ closedBall (0 : E) 1 ∧ f (g q) = q := fun q hq =>
    Function.invFunOn_pos (hf.surjOn (ball_subset_closedBall (hK' hq).1))
  have h2 : ∀ m ∈ over f K, g (f m) = m := fun m hm =>
    injective_over (fun h => (hK' hm.2).2 (subset_closure h)) (h1 _ hm.2).1 hm.1 (h1 _ hm.2).2
      rfl
  refine ⟨continuousOn_iff_isClosed.2 fun C hC => ⟨f '' (over f K ∩ C), ?_, ?_⟩, h1, h2,
    fun O hO hO' => ?_⟩
  · exact (((hf.isCompact_over hK).inter_right hC).image_of_continuousOn
      (hf.continuousOn.mono fun x hx => hx.1.1)).isClosed
  · refine Subset.antisymm (fun q ⟨hq, hqK⟩ => ⟨⟨g q, ⟨⟨(h1 q hqK).1, ?_⟩, hq⟩,
      (h1 q hqK).2⟩, hqK⟩) ?_
    · change f (g q) ∈ K
      rwa [(h1 q hqK).2]
    · rintro _ ⟨⟨m, ⟨hm, hmC⟩, rfl⟩, hq⟩
      exact ⟨by rwa [mem_preimage, h2 m hm], hq⟩
  · have : g '' O = over f O := by
      refine Subset.antisymm ?_ fun m hm => ⟨f m, hm.2, h2 m ⟨hm.1, hO hm.2⟩⟩
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨(h1 q (hO hq)).1, show f (g q) ∈ O by rwa [(h1 q (hO hq)).2]⟩
    rw [this]
    exact hf.isOpen_over hO' fun q hq => (hK' (hO hq)).1

/-- **The patch.**  Over a neighbourhood `B` of the singular value `w` there is a closed relation
`G` onto both sides which is the graph of `f` on the frontier, in which `w` is no singular value
and in which every singular point of either side has a model. -/
theorem IsBallMap.exists_patch [FiniteDimensional ℝ E] (hf : IsBallMap f) {w : E}
    (hw : w ∈ singular f) {ρ : ℝ} (hρ : 0 < ρ) {K : Set E} (hKc : IsClosed K)
    (hKS : K ⊆ singular f) :
    ∃ (B U : Set E) (G : Set (E × E)) (g g' h : E → E),
      (IsCompact B ∧ IsOpen U ∧ w ∈ U ∧ U ⊆ B ∧ B ⊆ closedBall w ρ ∩ ball 0 1) ∧
      (IsCompact G ∧ ∀ p ∈ G, p.1 ∈ over f B ∧ p.2 ∈ B) ∧
      (∀ p ∈ G, f p.1 ∈ B \ U ∨ p.2 ∈ B \ U → p.2 = f p.1) ∧
      (∀ m ∈ over f B, ∃ b, (m, b) ∈ G) ∧ (∀ b ∈ B, ∃ m, (m, b) ∈ G) ∧
      (∀ u ∈ B, u ∉ U → u ∉ singular f) ∧
      Continuous h ∧
      (∀ b, ¬ {m | (m, b) ∈ G}.Subsingleton → ∃ z ∈ singular f, z ∈ U ∧ z ∉ K ∧ b = g z ∧
        ∃ r c, IsModel f G b z r id c ∧ c '' closedBall z r ⊆ U ∧ closedBall z r ⊆ U) ∧
      ∀ m, ¬ {b | (m, b) ∈ G}.Subsingleton → ∃ u ∈ singular f, m = g' u ∧
        ∃ r c, IsModel f (Prod.swap ⁻¹' G) m u r h c ∧ c '' closedBall u r ⊆ over f U ∧
          h '' over f (closedBall u r) ⊆ U := by
  obtain ⟨j, B', U', hB'c, hU', hwU, hUB, hB'j, hj, hKU, hjfix, hB'reg, hjsph, hc1, hc2⟩ :=
    hf.exists_shift hw hρ hKc hKS
  obtain ⟨C, hC, hCn⟩ := exists_cone (hf.continuousOn.mono sphere_subset_closedBall)
    hf.bijOn_sphere
  set S := singular f
  set B := j '' closedBall 0 1
  set U := j '' ball 0 1
  set k : E ≃ₜ E := j.symm.trans C.symm
  have hkn : ∀ b, ‖k b‖ = ‖j.symm b‖ := fun b => by
    have := hCn (k b)
    simp only [k, Homeomorph.trans_apply, C.apply_symm_apply] at this ⊢
    exact this.symm
  have hkB : ∀ b, b ∈ B ↔ k b ∈ closedBall (0 : E) 1 := fun b => by
    rw [mem_closedBall_zero_iff, hkn, ← mem_closedBall_zero_iff]
    exact ⟨fun ⟨u, hu, e⟩ => by rw [← e, j.symm_apply_apply]; exact hu,
      fun h => ⟨_, h, j.apply_symm_apply b⟩⟩
  have hkU : ∀ b, b ∈ U ↔ k b ∈ ball (0 : E) 1 := fun b => by
    rw [mem_ball_zero_iff, hkn, ← mem_ball_zero_iff]
    exact ⟨fun ⟨u, hu, e⟩ => by rw [← e, j.symm_apply_apply]; exact hu,
      fun h => ⟨_, h, j.apply_symm_apply b⟩⟩
  have hksph : ∀ b ∈ B, b ∉ U → k b ∈ sphere (0 : E) 1 ∧ f (k b) = j.symm b := by
    intro b hb hbU
    have h1 : k b ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm]
      refine le_antisymm (mem_closedBall_zero_iff.1 ((hkB b).1 hb)) ?_
      by_contra! hlt
      exact hbU ((hkU b).2 (mem_ball_zero_iff.2 hlt))
    refine ⟨h1, ?_⟩
    rw [← hC h1]
    simp [k]
  have hB'B : B' ⊆ B := hB'j.trans (image_mono ball_subset_closedBall)
  have hjB' : ∀ u, j u ∈ B' → u ∈ B' := fun u h => by
    have : u = j u := j.injective (hjfix h).symm
    rwa [this]
  -- the relation
  set G : Set (E × E) := {p | p.1 ∈ closedBall 0 1 ∧ p.2 ∈ B ∧
    ((f p.1 ∈ B' ∧ k p.2 = p.1) ∨ (f p.1 ∈ B ∩ U'ᶜ ∧ j (f (k p.2)) = f p.1))}
  have key : ∀ m b, (m, b) ∈ G ↔ m ∈ closedBall (0 : E) 1 ∧ b ∈ B ∧
      ((f (k b) ∈ B' ∧ m = k b) ∨ (f (k b) ∉ B' ∧ f m = j (f (k b)))) := by
    intro m b
    constructor
    · rintro ⟨hm, hb, ⟨hfm, e⟩ | ⟨⟨hfm, hfm'⟩, e⟩⟩
      · exact ⟨hm, hb, Or.inl ⟨by rwa [e], e.symm⟩⟩
      · refine ⟨hm, hb, ?_⟩
        by_cases hu : f (k b) ∈ B'
        · have e' : f m = f (k b) := e.symm.trans (hjfix hu)
          exact Or.inl ⟨hu, injective_over (hB'reg _ (e' ▸ hu) hfm') hm ((hkB b).1 hb)
            rfl e'.symm⟩
        · exact Or.inr ⟨hu, e.symm⟩
    · rintro ⟨hm, hb, ⟨hu, rfl⟩ | ⟨hu, e⟩⟩
      · exact ⟨hm, hb, Or.inl ⟨hu, rfl⟩⟩
      · refine ⟨hm, hb, Or.inr ⟨⟨e ▸ mem_image_of_mem _ (hf.mapsTo ((hkB b).1 hb)), fun h => ?_⟩,
          e.symm⟩⟩
        exact hu (hjB' _ (e ▸ hUB h))
  have hmem : ∀ m b, (m, b) ∈ G → m ∈ over f B ∧ b ∈ B := by
    intro m b h
    obtain ⟨hm, hb, ⟨hu, rfl⟩ | ⟨-, e⟩⟩ := (key m b).1 h
    · exact ⟨⟨hm, hB'B hu⟩, hb⟩
    · exact ⟨⟨hm, show f m ∈ B from e ▸ mem_image_of_mem _ (hf.mapsTo ((hkB b).1 hb))⟩, hb⟩
  have hBc : IsCompact B := (isCompact_closedBall 0 1).image j.continuous
  have hUo : IsOpen U := j.isOpenMap _ isOpen_ball
  have hGc : IsCompact G := by
    refine ((isCompact_closedBall (0 : E) 1).prod hBc).of_isClosed_subset ?_
      fun p hp => ⟨hp.1, hp.2.1⟩
    have hcont : ContinuousOn (fun p : E × E => (f p.1, j (f (k p.2)), k p.2, p.1))
        (closedBall 0 1 ×ˢ B) := by
      refine (hf.continuousOn.comp continuousOn_fst fun p hp => hp.1).prodMk
        ((j.continuous.comp_continuousOn (hf.continuousOn.comp
          (k.continuous.comp continuous_snd).continuousOn fun p hp => (hkB _).1 hp.2)).prodMk
          ((k.continuous.comp continuous_snd).continuousOn.prodMk continuousOn_fst))
    have hcl : IsClosed {q : E × E × E × E | (q.1 ∈ B' ∧ q.2.2.1 = q.2.2.2) ∨
        (q.1 ∈ B ∩ U'ᶜ ∧ q.2.1 = q.1)} :=
      ((hB'c.preimage continuous_fst).inter (isClosed_eq (by fun_prop) (by fun_prop))).union
        (((hBc.isClosed.inter hU'.isClosed_compl).preimage continuous_fst).inter
          (isClosed_eq (by fun_prop) (by fun_prop)))
    convert hcont.preimage_isClosed_of_isClosed (isClosed_closedBall.prod hBc.isClosed) hcl using 1
    ext p
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  set g := Function.invFunOn f (closedBall (0 : E) 1)
  refine ⟨B, U, G, fun z => k.symm (g (j.symm z)), fun u => g (j u), k.symm,
    ⟨hBc, hUo, ?_, image_mono ball_subset_closedBall, hj⟩, ⟨hGc, fun p hp => hmem _ _ hp⟩,
    ?_, ?_, ?_, ?_, k.symm.continuous, ?_, ?_⟩
  · exact hB'j (hUB hwU)
  · -- the frontier
    rintro ⟨m, b⟩ hp hside
    obtain ⟨hm, hb, h⟩ := (key m b).1 hp
    suffices hbU : b ∉ U by
      obtain ⟨-, hfk⟩ := hksph b hb hbU
      rcases h with ⟨hu, -⟩ | ⟨-, e⟩
      · exfalso
        rw [hfk] at hu
        have h1 : b = j.symm b := by simpa using hjfix hu
        exact hbU (hB'j (h1 ▸ hu))
      · change b = f m
        rw [e, hfk, j.apply_symm_apply]
    rcases hside with ⟨hfB, hfU⟩ | ⟨-, hbU⟩
    · intro hbU
      rcases h with ⟨hu, rfl⟩ | ⟨-, e⟩
      · exact hfU (hB'j hu)
      · refine hfU ?_
        rw [show f m = j (f (k b)) from e]
        refine mem_image_of_mem _ (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1
          (hf.mapsTo ((hkB b).1 hb))).lt_of_ne fun h1 => ?_))
        have h2 := (hf.sphere_iff _ ((hkB b).1 hb)).1 (mem_sphere_zero_iff_norm.2 h1)
        exact (mem_ball_zero_iff.1 ((hkU b).1 hbU)).ne (mem_sphere_zero_iff_norm.1 h2)
    · exact hbU
  · -- onto the source
    intro m hm
    by_cases hu : f m ∈ B'
    · refine ⟨k.symm m, (key _ _).2 ⟨hm.1, (hkB _).2 (by simpa using hm.1), Or.inl ?_⟩⟩
      simpa using hu
    · obtain ⟨u, hu1, hu2⟩ := hm.2
      obtain ⟨x, hx, rfl⟩ := hf.surjOn hu1
      refine ⟨k.symm x, (key _ _).2 ⟨hm.1, (hkB _).2 (by simpa using hx), Or.inr ⟨?_, ?_⟩⟩⟩
      · rw [k.apply_symm_apply]
        exact fun h => hu (by rw [← hu2, hjfix h]; exact h)
      · rw [k.apply_symm_apply, hu2]
  · -- onto the target
    intro b hb
    by_cases hu : f (k b) ∈ B'
    · exact ⟨k b, (key _ _).2 ⟨(hkB b).1 hb, hb, Or.inl ⟨hu, rfl⟩⟩⟩
    · obtain ⟨m, hm, e⟩ := hf.surjOn (ball_subset_closedBall
        (hj (mem_image_of_mem j (hf.mapsTo ((hkB b).1 hb)))).2)
      exact ⟨m, (key _ _).2 ⟨hm, hb, Or.inr ⟨hu, e⟩⟩⟩
  · rintro _ ⟨u, hu, rfl⟩ hU
    refine hjsph u (mem_sphere_zero_iff_norm.2
      ((mem_closedBall_zero_iff.1 hu).eq_or_lt.resolve_right
      fun h => hU (mem_image_of_mem _ (mem_ball_zero_iff.2 h))))
  · -- models of singular values
    intro b hb
    obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := not_subsingleton_iff.1 hb
    obtain ⟨hm₁D, hbB, h₁⟩ := (key _ _).1 hm₁
    obtain ⟨hm₂D, -, h₂⟩ := (key _ _).1 hm₂
    rcases h₁ with ⟨hu, rfl⟩ | ⟨hu, e₁⟩
    · rcases h₂ with ⟨-, rfl⟩ | ⟨hu', -⟩
      · exact absurd rfl hne
      · exact absurd hu hu'
    rcases h₂ with ⟨hu', -⟩ | ⟨-, e₂⟩
    · exact absurd hu' hu
    set u := f (k b) with hudef
    have hzS : j u ∈ S := fun h => hne (h ⟨hm₁D, e₁⟩ ⟨hm₂D, e₂⟩)
    have huD : u ∈ closedBall (0 : E) 1 := hf.mapsTo ((hkB b).1 hbB)
    have hucl := hc1 u huD hu hzS
    have hub : u ∈ ball (0 : E) 1 := mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 huD).lt_of_ne fun e => hjsph u (mem_sphere_zero_iff_norm.2 e) hzS)
    set O := j '' (ball 0 1 ∩ B'ᶜ ∩ (closure S)ᶜ)
    have hO : IsOpen O :=
      j.isOpenMap _ ((isOpen_ball.inter hB'c.isOpen_compl).inter isClosed_closure.isOpen_compl)
    obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1
      (hO.mem_nhds (mem_image_of_mem j ⟨⟨hub, hu⟩, hucl⟩))
    have hK : j.symm '' closedBall (j u) r ⊆ ball 0 1 \ closure S := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hrO hq
      rw [j.symm_apply_apply]
      exact ⟨hv.1.1, hv.2⟩
    obtain ⟨hgc, hg1, hg2, hgo⟩ := hf.inverse (j.symm.isClosedMap _ isClosed_closedBall) hK
    replace hg1 : ∀ q ∈ j.symm '' closedBall (j u) r,
        g q ∈ closedBall (0 : E) 1 ∧ f (g q) = q := hg1
    replace hg2 : ∀ m ∈ over f (j.symm '' closedBall (j u) r), g (f m) = m := hg2
    have hq : ∀ q ∈ closedBall (j u) r, f (g (j.symm q)) = j.symm q ∧ j.symm q ∉ B' ∧
        g (j.symm q) ∈ closedBall (0 : E) 1 := fun q hq => by
      obtain ⟨v, hv, rfl⟩ := hrO hq
      have := hg1 _ (mem_image_of_mem _ hq)
      rw [j.symm_apply_apply] at this ⊢
      exact ⟨this.2, hv.1.2, this.1⟩
    have hrsub : closedBall (j u) r ⊆ ball (0 : E) 1 := fun q hq' =>
      (hj (image_mono (fun v hv => ball_subset_closedBall hv.1.1) (hrO hq'))).2
    have hcenter : k.symm (g (j.symm (j u))) = b := by
      rw [j.symm_apply_apply, show g u = k b from
        hg2 _ ⟨(hkB b).1 hbB, ⟨j u, mem_closedBall_self hr.le, j.symm_apply_apply u⟩⟩,
        k.symm_apply_apply]
    refine ⟨j u, hzS, mem_image_of_mem _ hub,
      fun e => hu (hjB' u (hUB (hKU ⟨e, mem_image_of_mem _ huD⟩))), hcenter.symm,
      r, fun q => k.symm (g (j.symm q)),
      { pos := hr
        mem_singular := hzS
        subset := hrsub
        continuousOn_a := continuousOn_id
        injOn_a := Function.injective_id.injOn
        isOpen_a := by
          rw [image_id]
          exact hf.isOpen_over isOpen_ball (ball_subset_closedBall.trans hrsub)
        continuousOn_c := k.symm.continuous.comp_continuousOn
          (hgc.comp j.symm.continuous.continuousOn (mapsTo_image _ _))
        injOn_c := fun q₁ h₁ q₂ h₂ e => ?_
        isOpen_c := ?_
        center := hcenter
        mem := fun m hm => ?_
        eq_of_mem := ?_ }, ?_, fun q hq' => ?_⟩
    · have e' := congrArg f (k.symm.injective e)
      rw [(hq q₁ h₁).1, (hq q₂ h₂).1] at e'
      exact j.symm.injective e'
    · rw [show (fun q => k.symm (g (j.symm q))) = k.symm ∘ g ∘ j.symm from rfl, image_comp,
        image_comp]
      exact k.symm.isOpenMap _
        (hgo _ (image_mono ball_subset_closedBall) (j.symm.isOpenMap _ isOpen_ball))
    · obtain ⟨h1, h2, h3⟩ := hq _ hm.2
      refine (key _ _).2 ⟨hm.1, (hkB _).2 (by simpa using h3), Or.inr ?_⟩
      simpa [h1] using h2
    · rintro ⟨m, b'⟩ hp hside
      obtain ⟨hm, hb', h⟩ := (key _ _).1 hp
      rcases hside with ⟨m', hm', rfl⟩ | ⟨q, hq', rfl⟩
      · obtain ⟨h1, h2, -⟩ := hq _ hm'.2
        refine ⟨m', hm', Prod.ext rfl ?_⟩
        rcases h with ⟨hu'', em⟩ | ⟨-, e⟩
        · refine absurd ?_ h2
          change m' = k b' at em
          rw [em]
          have h3 : j.symm (f (k b')) = f (k b') :=
            j.injective (by rw [j.apply_symm_apply]; exact (hjfix hu'').symm)
          rwa [h3]
        · change b' = k.symm (g (j.symm (f m')))
          rw [show f m' = j (f (k b')) from e, j.symm_apply_apply,
            hg2 _ ⟨(hkB b').1 hb', ⟨_, hm'.2, by rw [show f m' = j (f (k b')) from e,
              j.symm_apply_apply]⟩⟩, k.symm_apply_apply]
      · obtain ⟨h1, h2, -⟩ := hq q hq'
        simp only [k.apply_symm_apply, h1, h2, false_and, not_false_eq_true, true_and,
          false_or, j.apply_symm_apply] at h
        refine ⟨m, ⟨hm, show f m ∈ _ from h ▸ hq'⟩, ?_⟩
        rw [h]
        rfl
    · rintro _ ⟨q, hq', rfl⟩
      rw [hkU, k.apply_symm_apply, mem_ball_zero_iff]
      refine (mem_closedBall_zero_iff.1 (hq q hq').2.2).lt_of_ne fun e => ?_
      have h1 := (hf.sphere_iff _ (hq q hq').2.2).2 (mem_sphere_zero_iff_norm.2 e)
      rw [(hq q hq').1, mem_sphere_zero_iff_norm] at h1
      exact (mem_ball_zero_iff.1 (hK (mem_image_of_mem _ hq')).1).ne h1
    · exact image_mono (fun v hv => hv.1.1) (hrO hq')
  · -- models of singular points of the source
    intro m hm
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := not_subsingleton_iff.1 hm
    obtain ⟨hmD, hb₁B, h₁⟩ := (key _ _).1 hb₁
    obtain ⟨-, hb₂B, h₂⟩ := (key _ _).1 hb₂
    have hsame : f (k b₁) ∉ B' ∧ f (k b₁) = f (k b₂) ∧ f m = j (f (k b₁)) := by
      rcases h₁ with ⟨hu, e₁⟩ | ⟨hu, e₁⟩ <;> rcases h₂ with ⟨hu', e₂⟩ | ⟨hu', e₂⟩
      · exact absurd (k.injective (e₁.symm.trans e₂)) hne
      · refine absurd (hjB' (f (k b₂)) ?_) hu'
        rw [← e₂, e₁]; exact hu
      · refine absurd (hjB' (f (k b₁)) ?_) hu
        rw [← e₁, e₂]; exact hu'
      · exact ⟨hu, j.injective (e₁.symm.trans e₂), e₁⟩
    obtain ⟨hu, heq, e₁⟩ := hsame
    set u := f (k b₁) with hudef
    have huS : u ∈ S := fun h => hne (k.injective (h ⟨(hkB _).1 hb₁B, hudef.symm⟩
      ⟨(hkB _).1 hb₂B, heq.symm⟩))
    have hub := hf.singular_subset huS
    obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.mem_iff.1
      (((isOpen_ball.inter hB'c.isOpen_compl).inter
        (isClosed_closure.isOpen_compl.preimage j.continuous)).mem_nhds
        (show u ∈ ball (0 : E) 1 ∩ B'ᶜ ∩ j ⁻¹' (closure S)ᶜ from ⟨⟨hub, hu⟩, hc2 u huS hu⟩))
    have hK : j '' closedBall u r ⊆ ball 0 1 \ closure S := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨(hj (mem_image_of_mem _ (ball_subset_closedBall (hrO hq).1.1))).2, (hrO hq).2⟩
    obtain ⟨hgc, hg1, hg2, hgo⟩ := hf.inverse (j.isClosedMap _ isClosed_closedBall) hK
    replace hg1 : ∀ q ∈ j '' closedBall u r,
        g q ∈ closedBall (0 : E) 1 ∧ f (g q) = q := hg1
    replace hg2 : ∀ m ∈ over f (j '' closedBall u r), g (f m) = m := hg2
    have hcenter : g (j u) = m := by
      rw [← e₁]
      exact hg2 m ⟨hmD, ⟨u, mem_closedBall_self hr.le, e₁.symm⟩⟩
    have hxU : ∀ x ∈ over f (closedBall u r), k.symm x ∈ U := fun x hx => by
      rw [hkU, k.apply_symm_apply, mem_ball_zero_iff]
      refine (mem_closedBall_zero_iff.1 hx.1).lt_of_ne fun e => ?_
      exact (mem_ball_zero_iff.1 (hrO hx.2).1.1).ne
        (mem_sphere_zero_iff_norm.1 ((hf.sphere_iff x hx.1).2 (mem_sphere_zero_iff_norm.2 e)))
    refine ⟨u, huS, hcenter.symm, r, fun q => g (j q),
      { pos := hr
        mem_singular := huS
        subset := fun q hq => (hrO hq).1.1
        continuousOn_a := k.symm.continuous.continuousOn
        injOn_a := k.symm.injective.injOn
        isOpen_a := k.symm.isOpenMap _
          (hf.isOpen_over isOpen_ball fun q hq => (hrO (ball_subset_closedBall hq)).1.1)
        continuousOn_c := hgc.comp j.continuous.continuousOn (mapsTo_image _ _)
        injOn_c := fun q₁ h₁ q₂ h₂ e => ?_
        isOpen_c := ?_
        center := hcenter
        mem := fun x hx => ?_
        eq_of_mem := ?_ }, ?_, image_subset_iff.2 hxU⟩
    · have e' := congrArg f e
      rw [(hg1 _ (mem_image_of_mem _ h₁)).2, (hg1 _ (mem_image_of_mem _ h₂)).2] at e'
      exact j.injective e'
    · rw [show (fun q => g (j q)) = g ∘ j from rfl, image_comp]
      exact hgo _ (image_mono ball_subset_closedBall) (j.isOpenMap _ isOpen_ball)
    · obtain ⟨h1, h2⟩ := hg1 _ (mem_image_of_mem j hx.2)
      refine (key _ _).2 ⟨h1, (hkB _).2 (by simpa using hx.1), Or.inr ⟨?_, ?_⟩⟩
      · rw [k.apply_symm_apply]; exact (hrO hx.2).1.2
      · rw [k.apply_symm_apply]; exact h2
    · rintro ⟨b, m'⟩ hp hside
      obtain ⟨hm', hb, h⟩ := (key _ _).1 hp
      rcases hside with ⟨x, hx, rfl⟩ | ⟨q, hq, rfl⟩
      · refine ⟨x, hx, Prod.ext rfl ?_⟩
        simp only [k.apply_symm_apply] at h
        replace h := (h.resolve_left fun h' => (hrO hx.2).1.2 h'.1).2
        change m' = g (j (f x))
        rw [← h, hg2 m' ⟨hm', ⟨_, hx.2, h.symm⟩⟩]
      · obtain ⟨-, h2⟩ := hg1 _ (mem_image_of_mem j hq)
        rcases h with ⟨hu', e⟩ | ⟨-, e⟩
        · refine absurd (hjB' q ?_) (hrO hq).1.2
          change g (j q) = k b at e
          rw [← h2, e]; exact hu'
        · change f (g (j q)) = _ at e
          rw [h2] at e
          refine ⟨k b, ⟨(hkB b).1 hb, show f (k b) ∈ _ from j.injective e ▸ hq⟩,
            Prod.ext (k.symm_apply_apply b).symm ?_⟩
          change g (j q) = g (j (f (k b)))
          rw [j.injective e]
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨h1, h2⟩ := hg1 _ (mem_image_of_mem j hq)
      exact ⟨h1, show f (g (j q)) ∈ U by rw [h2]; exact mem_image_of_mem j (hrO hq).1.1⟩

end TopologicalFour.BallToBall
