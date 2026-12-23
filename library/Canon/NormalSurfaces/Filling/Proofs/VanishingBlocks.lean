/-
The ball made by the balls over a component that vanishes.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.Fold
import Canon.NormalSurfaces.BallJoins.Proofs.Ring
import Canon.NormalSurfaces.Filling.Proofs.VanishingRing

/-!
# The ring of balls round a segment of an edge

Round the edge the balls over an interval close up to one ball, or one ball is folded round the
segment.

## Main results

* `NormalSurfaces.State.IsSpan.exists_isBallPair_blocks`: **they make a ball.**
-/

open Set Topology NormalSurface BallCut TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- The fourth corner beside three. -/
def otherCorner (a b c : Fin 4) : Fin 4 := 2 - a - b - c

/-- The fourth corner is none of the three, comes back to the third, and with it is all corners
beside the first two. -/
theorem otherCorner_spec : ∀ a b c, a ≠ b → c ≠ a → c ≠ b →
    otherCorner a b c ≠ a ∧ otherCorner a b c ≠ b ∧ otherCorner a b c ≠ c ∧
      otherCorner a b (otherCorner a b c) = c ∧
      ∀ f, f ≠ a → f ≠ b → f = c ∨ f = otherCorner a b c := by
  unfold otherCorner
  decide

namespace State.IsSpan

variable {Q : State g N} {P : τ → Set (Point N)} {e : g.EndPair} {i j : ℕ}
  (h : Q.IsSpan P e i j) {t : τ} {a b c : Fin 4}
  {F : ∀ t, BallFilling simplexBoundary (Q.faceSides t)}

/-- The faces at an interval of a class: the interval with the corner opposite the face. -/
abbrev EdgeSide (g : TetrahedralGluing τ) (e : g.EndPair) :=
  {w : τ × Fin 4 × Fin 4 × Fin 4 //
    g.endPair (w.1, w.2.1, w.2.2.1) = e ∧ w.2.2.2 ≠ w.2.1 ∧ w.2.2.2 ≠ w.2.2.1}

/-- The face glued to a face at an interval. -/
def across (w : EdgeSide g e) : EdgeSide g e :=
  let σ := g.vertexMap (w.1.1, w.1.2.2.2)
  ⟨((g.partner (w.1.1, w.1.2.2.2)).1, σ w.1.2.1, σ w.1.2.2.1, σ w.1.2.2.2),
    (g.endPair_map w.2.2.1 w.2.2.2).trans w.2.1, σ.injective.ne w.2.2.1, σ.injective.ne w.2.2.2⟩

/-- Gluing goes back. -/
theorem involutive_across : Function.Involutive (across (g := g) (e := e)) := fun w => by
  refine Subtype.ext ?_
  simp only [across, g.vertexMap_self (w.1.1, w.1.2.2.2), Prod.mk.eta, g.partner_partner,
    g.vertexMap_partner, Equiv.Perm.inv_def]
  rw [← g.vertexMap_self (w.1.1, w.1.2.2.2)]
  simp

/-- No face is glued to itself. -/
theorem across_ne (w : EdgeSide g e) : across w ≠ w := fun e' => by
  have e'' := congrArg Subtype.val e'
  simp only [across, Prod.ext_iff] at e''
  exact g.partner_ne (w.1.1, w.1.2.2.2)
    (Prod.ext e''.1 ((g.vertexMap_self _).symm.trans e''.2.2.2))

include h

/-- The other face at the same interval. -/
def beside (w : EdgeSide g e) : EdgeSide g e :=
  ⟨(w.1.1, w.1.2.1, w.1.2.2.1, otherCorner w.1.2.1 w.1.2.2.1 w.1.2.2.2), w.2.1,
    (otherCorner_spec _ _ _ (h.ne _ _ _ w.2.1) w.2.2.1 w.2.2.2).1,
    (otherCorner_spec _ _ _ (h.ne _ _ _ w.2.1) w.2.2.1 w.2.2.2).2.1⟩

/-- The other face of the other face is the face. -/
theorem involutive_beside : Function.Involutive h.beside := fun w => Subtype.ext
  (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
    (otherCorner_spec _ _ _ (h.ne _ _ _ w.2.1) w.2.2.1 w.2.2.2).2.2.2.1)))

/-- The other face is another. -/
theorem beside_ne (w : EdgeSide g e) : h.beside w ≠ w := fun e' =>
  (otherCorner_spec _ _ _ (h.ne _ _ _ w.2.1) w.2.2.1 w.2.2.2).2.2.1
    (congrArg (fun z => z.2.2.2) (congrArg Subtype.val e'))

/-- The faces at the intervals of a class are joined by gluing and passing beside. -/
theorem eq_univ_of_closed (S : Set (EdgeSide g e)) (hS : S.Nonempty)
    (hclosed : ∀ w ∈ S, h.beside w ∈ S ∧ across w ∈ S) : S = univ := by
  obtain ⟨⟨⟨s, a, b, c⟩, he, hca, hcb⟩, hS⟩ := hS
  have hflipmem : ∀ {s a b c} (he : g.endPair (s, a, b) = e) (hca : c ≠ a) (hcb : c ≠ b),
      (⟨(s, a, b, c), he, hca, hcb⟩ : EdgeSide g e) ∈ S → ∀ f (hfa : f ≠ a) (hfb : f ≠ b),
        (⟨(s, a, b, f), he, hfa, hfb⟩ : EdgeSide g e) ∈ S := by
    intro s a b c he hca hcb hw f hfa hfb
    rcases (otherCorner_spec a b c (h.ne s a b he) hca hcb).2.2.2.2 f hfa hfb with rfl | rfl
    exacts [hw, (hclosed _ hw).1]
  refine eq_univ_of_forall fun ⟨⟨s', a', b', c'⟩, he', hca', hcb'⟩ => ?_
  exact forall_of_endPair_eq (S := fun u v w => ∀ f (hu : g.endPair (u, v, w) = e) (hfv : f ≠ v)
      (hfw : f ≠ w), (⟨(u, v, w, f), hu, hfv, hfw⟩ : EdgeSide g e) ∈ S)
    (fun u v w f hu hfv hfw hall f' hu' h1 h2 => hflipmem hu'
      ((g.vertexMap (u, f)).injective.ne hfv) ((g.vertexMap (u, f)).injective.ne hfw)
      (hclosed _ (hall f hu hfv hfw)).2 f' h1 h2)
    he (fun f hu h1 h2 => hflipmem hu hca hcb hS f h1 h2) he' c' he' hca' hcb'

/-- Unless a glued face is the other face, no face at an interval is glued to the other one with
the same ends. -/
theorem false_of_glued_beside (hne : ∀ w : EdgeSide g e, across w ≠ h.beside w) (s : τ)
    (a b f : Fin 4) (hx : g.endPair (s, a, b) = e) (hfa : f ≠ a) (hfb : f ≠ b)
    (h1 : (g.partner (s, f)).1 = s) (h2 : g.vertexMap (s, f) a = a)
    (h3 : g.vertexMap (s, f) b = b) : False := by
  refine hne ⟨(s, a, b, f), hx, hfa, hfb⟩
    (Subtype.ext (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 ?_))))
  have hσ := (g.vertexMap (s, f)).injective
  exact ((otherCorner_spec a b f (h.ne s a b hx) hfa hfb).2.2.2.2 _
    (fun e'' => hfa (hσ (e''.trans h2.symm))) (fun e'' => hfb (hσ (e''.trans h3.symm)))
    ).resolve_left fun e'' =>
      g.partner_ne (s, f) (Prod.ext h1 ((g.vertexMap_self (s, f)).symm.trans e''))

/-- The images of the balls at two different intervals meet in the segment and in the regions of
the faces they share. -/
theorem inter_image_block_subset (hrev : g.HasNoReversedEdge)
    {k : ∀ x : {x : τ × Fin 4 × Fin 4 // g.endPair x = e}, (F x.1.1).index}
    (hkc : ∀ x, (F x.1.1).colour (k x) = false)
    (hk : ∀ x, ∀ p ∈ Point.edgeSpan N x.1.2.1 x.1.2.2 i j,
      (F x.1.1).part (k x) = Q.dual.boundaryPart x.1.1 p)
    {t₀ : τ} {a₀ b₀ : Fin 4} (he₀ : g.endPair (t₀, a₀, b₀) = e) (w w' : EdgeSide g e)
    (hne₁ : w' ≠ w) (hne₂ : w' ≠ h.beside w) :
    (fun y => (Quot.mk g.Glued ⟨w.1.1, y⟩ : g.space)) ''
        (F w.1.1).block (k ⟨(w.1.1, w.1.2.1, w.1.2.2.1), w.2.1⟩) ∩
      (fun y => Quot.mk g.Glued ⟨w'.1.1, y⟩) ''
        (F w'.1.1).block (k ⟨(w'.1.1, w'.1.2.1, w'.1.2.2.1), w'.2.1⟩) ⊆
      (fun y => Quot.mk g.Glued ⟨t₀, y⟩) '' spanArc N a₀ b₀ i j ∪
        ⋃ x ∈ {x | (x = w ∨ x = h.beside w) ∧ (across x = w' ∨ across x = h.beside w')},
          (fun y => Quot.mk g.Glued ⟨x.1.1, y⟩) ''
            Q.spanRegion x.1.1 x.1.2.1 x.1.2.2.1 i j x.1.2.2.2 := by
  rintro z ⟨⟨y, hy, hyz⟩, ⟨y', hy', hyz'⟩⟩
  obtain ⟨⟨s, a, b, c⟩, hwe, hca, hcb⟩ := w
  obtain ⟨⟨s', a', b', c'⟩, hwe', hca', hcb'⟩ := w'
  have hall := (otherCorner_spec a b c (h.ne s a b hwe) hca hcb).2.2.2.2
  rcases h.eq_or_of_choice hrev hkc hk ⟨(s, a, b), hwe⟩ ⟨(s', a', b'), hwe'⟩ y hy y'
    hy' (hyz.trans hyz'.symm) with
    ⟨hx, -⟩ | ⟨h1, -⟩ | ⟨f, hfa, hfb, hyf, -, hx, -⟩
  · simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    rcases hall c' hca' hcb' with rfl | rfl
    exacts [absurd rfl hne₁, absurd rfl hne₂]
  · exact .inl ((image_mk_spanArc hwe he₀).superset ⟨y, h1, hyz⟩)
  · refine .inr (mem_iUnion₂.2 ⟨⟨(s, a, b, f), hwe, hfa, hfb⟩, ⟨?_, ?_⟩, y, hyf, hyz⟩)
    · rcases hall f hfa hfb with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    set σ := g.vertexMap (s, f)
    have hσ := σ.injective
    rcases (otherCorner_spec _ _ _ (hσ.ne (h.ne s a b hwe)) hca' hcb').2.2.2.2 (σ f) (hσ.ne hfa)
      (hσ.ne hfb) with e' | e'
    · exact .inl (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl e'))))
    · exact .inr (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl e'))))

omit h in
/-- When the two faces at an interval are glued to each other with the same ends, the class is
this one interval. -/
theorem eq_of_partner_self {s : τ} {a b c d : Fin 4} (he : g.endPair (s, a, b) = e)
    (hall : ∀ f, f ≠ a → f ≠ b → f = c ∨ f = d) (hpd : g.partner (s, c) = (s, d))
    (hσa : g.vertexMap (s, c) a = a) (hσb : g.vertexMap (s, c) b = b)
    (x : {x : τ × Fin 4 × Fin 4 // g.endPair x = e}) : x.1 = (s, a, b) := by
  have hps : (g.partner (s, c)).1 = s := congrArg Prod.fst hpd
  set σ := g.vertexMap (s, c)
  revert x
  rintro ⟨⟨s', a', b'⟩, he'⟩
  refine forall_of_endPair_eq (S := fun s' a' b' => (s', a', b') = (s, a, b)) ?_ he rfl he'
  rintro s₁ a₁ b₁ f - hfa hfb e'
  simp only [Prod.mk.injEq] at e'
  obtain ⟨h1, h2, h3⟩ := e'
  subst s₁ a₁ b₁
  obtain rfl | rfl := (hall f hfa hfb).imp Eq.symm Eq.symm
  · rw [hps, hσa, hσb]
  · have h1 : g.partner (s, d) = (s, c) := by rw [← hpd, g.partner_partner]
    have h2 : g.vertexMap (s, d) = σ⁻¹ := by rw [← hpd, g.vertexMap_partner]
    rw [h1, h2, Equiv.Perm.inv_def, (Equiv.symm_apply_eq _).2 hσa.symm,
      (Equiv.symm_apply_eq _).2 hσb.symm]

/-- A gluing of the two faces at an interval with the same ends carries the rim of the one region
onto that of the other. -/
theorem image_rim {s : τ} {a b c d : Fin 4} (he : g.endPair (s, a, b) = e) (hca : c ≠ a)
    (hcb : c ≠ b) (hps : (g.partner (s, c)).1 = s) (hσa : g.vertexMap (s, c) a = a)
    (hσb : g.vertexMap (s, c) b = b) (hσc : g.vertexMap (s, c) c = d) :
    permPoint (g.vertexMap (s, c)) '' (Q.spanRegion s a b i j c ∩
        (spanArc N a b i j ∪ Q.spanRegion s a b i j c ∩ Q.faceSides s true)) =
      Q.spanRegion s a b i j d ∩
        (spanArc N a b i j ∪ Q.spanRegion s a b i j d ∩ Q.faceSides s true) := by
  set σ := g.vertexMap (s, c)
  set Rc := Q.spanRegion s a b i j c
  set Rd := Q.spanRegion s a b i j d
  have hI := h.image_spanRegion he hca hcb
  rw [hps, hσa, hσb, hσc] at hI
  have hT : permPoint σ '' (Rc ∩ Q.faceSides s true) = Rd ∩ Q.faceSides s true := by
    have hiff := fun z (hz : z ∈ Rc) => (Q.isDivision_faceSides).mem_iff s c true z
      (h.spanRegion_subset he hca hcb hz)
    rw [hps] at hiff
    refine subset_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨z, ⟨hz, hzY⟩, rfl⟩
      exact ⟨hI.subset (mem_image_of_mem _ hz), (hiff z hz).2 hzY⟩
    · obtain ⟨z', hz', rfl⟩ := hI.superset hz.1
      exact ⟨z', ⟨hz', (hiff z' hz').1 hz.2⟩, rfl⟩
  rw [image_inter (permPoint σ).injective, image_union, hT, hI, image_permPoint_spanArc,
    hσa, hσb]

/-- The ball over an interval whose two faces at the edge are glued to each other, with the same
ends: it is folded round the segment. -/
private theorem exists_isBallPair_fold (hM : TopManifold.IsClosedManifold 3 g.space)
    {k : ∀ x : {x : τ × Fin 4 × Fin 4 // g.endPair x = e}, (F x.1.1).index}
    (hkc : ∀ x, (F x.1.1).colour (k x) = false)
    (hk : ∀ x, ∀ p ∈ Point.edgeSpan N x.1.2.1 x.1.2.2 i j,
      (F x.1.1).part (k x) = Q.dual.boundaryPart x.1.1 p)
    {s : τ} {a b c d : Fin 4} (he : g.endPair (s, a, b) = e) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) (hall : ∀ f, f ≠ a → f ≠ b → f = c ∨ f = d)
    (hps : (g.partner (s, c)).1 = s) (hσa : g.vertexMap (s, c) a = a)
    (hσb : g.vertexMap (s, c) b = b) (hσc : g.vertexMap (s, c) c = d) :
    ∃ R, IsBallPair (EuclideanSpace ℝ (Fin 3))
      (⋃ x, (fun y => Quot.mk g.Glued ⟨x.1.1, y⟩) '' (F x.1.1).block (k x)) R := by
  have : T2Space g.space := hM.2.1
  have hrev := g.hasNoReversedEdge_of_isClosedManifold hM
  let mk : τ → (stdSimplex ℝ (Fin 4)) → g.space := fun s y => Quot.mk g.Glued ⟨s, y⟩
  have hmk : ∀ s, Continuous (mk s) := fun s => continuous_quot_mk.comp continuous_sigmaMk
  have hpart := h.spanRegion_subset_part_choice hk
  have hblock := fun x f h1 h2 => (hpart x f h1 h2).trans ((F _).part_subset_block _)
  have hcases := h.eq_or_of_choice hrev hkc hk
  have hab := h.ne s a b he
  set σ := g.vertexMap (s, c)
  have hpd : g.partner (s, c) = (s, d) :=
    Prod.ext hps ((g.vertexMap_self (s, c)).symm.trans hσc)
  -- the class is this one interval
  have hone := eq_of_partner_self he hall hpd hσa hσb
  let x₀ : {x : τ × Fin 4 × Fin 4 // g.endPair x = e} := ⟨(s, a, b), he⟩
  have hunion : (⋃ x, mk x.1.1 '' (F x.1.1).block (k x)) = mk s '' (F s).block (k x₀) := by
    refine subset_antisymm (iUnion_subset fun x => ?_)
      (subset_iUnion (fun x => mk x.1.1 '' (F x.1.1).block (k x)) x₀)
    rw [show x = x₀ from Subtype.ext (hone x)]
  show ∃ R, IsBallPair (EuclideanSpace ℝ (Fin 3)) (⋃ x, mk x.1.1 '' (F x.1.1).block (k x)) R
  rw [hunion]
  obtain ⟨p, hp, -⟩ := h.exists_mem_edgeSpan he
  obtain ⟨l, -, hlk, htouch, honly⟩ := h.exists_only_neighbour he hp (hkc x₀) (hk x₀ p hp)
  set K := (F s).block (k x₀)
  set Rc := Q.spanRegion s a b i j c
  set Rd := Q.spanRegion s a b i j d
  set A := spanArc N a b i j
  have hcaps : (⋃ m : {m // m ≠ k x₀}, K ∩ (F s).block m) = K ∩ (F s).block l := by
    refine subset_antisymm (iUnion_subset fun m z hz => ?_)
      (subset_iUnion (fun m : {m // m ≠ k x₀} => K ∩ (F s).block m) ⟨l, hlk⟩)
    rwa [← honly m.1 m.2 ((F s).part_inter_nonempty m.2.symm ⟨z, hz⟩)]
  have hU := (F s).isBallPair_cap _ _ hlk.symm htouch
  have hpk : (F s).part (k x₀) = Rc ∪ Rd :=
    (hk x₀ p hp).trans (h.boundaryPart_eq he hca hcb hda hdb hdc hp)
  have hFU := fun f h1 h2 => h.spanRegion_inter_cap (f := f) he (hpart x₀ f h1 h2) (hkc x₀) hlk
    honly
  have hblock₀ : IsBallPair (EuclideanSpace ℝ (Fin 3)) K
      ((F s).part (k x₀) ∪ K ∩ (F s).block l) :=
    hcaps ▸ (F s).isBallPair_block (k x₀)
  have hstep : ∀ {f z}, z ∈ Q.spanRegion s a b i j f → z ∉ A → f ≠ a → f ≠ b →
      f = c → permPoint σ z ∈ Rd ∧ permPoint σ z ∉ A := by
    rintro f z hz hzA - - rfl
    have h1 := h.image_spanRegion he hca hcb
    rw [hps, hσa, hσb, hσc] at h1
    refine ⟨h1.subset (mem_image_of_mem _ hz), fun hA' => hzA ?_⟩
    have h2 : permPoint σ '' A = A := by rw [image_permPoint_spanArc, hσa, hσb]
    obtain ⟨z', hz', e'⟩ := h2.superset hA'
    rwa [← (permPoint σ).injective e']
  refine ⟨_, isBallPair_image_fold (E := A ∩ spanEnds N b i j) hblock₀
    (h.isBallPair_spanRegion he hca hcb) hU
    (isBallPair_spanArc hab h.one_le h.le h.le_order) ?_
    (h.spanRegion_inter_spanRegion he hca hcb hda hdb hdc) subset_union_left subset_union_left
    (C' := A ∪ Rd ∩ Q.faceSides s true) (hFU c hca hcb) (hFU d hda hdb) ?_
    (hmk s).continuousOn (fun y hy y' hy' e' => ?_) (fun y hy y' hy' e' => ?_) ?_ ?_⟩
  · rw [← hpk]
    exact (inter_eq_right.2 (union_subset ((F s).part_subset_block _) inter_subset_left)).symm
  · rw [← union_inter_distrib_right, ← hpk]
    refine subset_antisymm (fun z hz => ⟨hz.2.1, hz.1⟩) fun z hz => ⟨hz.2, hz.1, ?_⟩
    exact ((F s).block_inter l).subset ⟨hz.2.2, (F s).part_subset _ hz.1⟩
  · rcases hcases x₀ x₀ y hy.1 y' hy'.1 e' with ⟨-, rfl⟩ | ⟨h1, h2⟩ |
      ⟨f, hfa, hfb, hyf, hyA, -, rfl⟩
    · rfl
    · exact h.eq_of_mem_spanArc hrev he h1 h2 e'
    · obtain rfl | rfl := (hall f hfa hfb).imp Eq.symm Eq.symm
      · exact absurd (hstep hyf hyA hfa hfb rfl) hy'.2
      · exact absurd ⟨hyf, hyA⟩ hy.2
  · rcases hcases x₀ x₀ y (hblock x₀ d hda hdb hy) y' (hblock x₀ d hda hdb hy') e' with
      ⟨-, rfl⟩ | ⟨h1, h2⟩ | ⟨f, hfa, hfb, hyf, hyA, -, rfl⟩
    · rfl
    · exact h.eq_of_mem_spanArc hrev he h1 h2 e'
    · obtain rfl | rfl := (hall f hfa hfb).imp Eq.symm Eq.symm
      · exact absurd ((h.spanRegion_inter_spanRegion he hca hcb hda hdb hdc).subset ⟨hyf, hy⟩)
          hyA
      · -- glued back into the face at `c`
        have h1 := h.image_spanRegion (t := s) he hfa hfb
        have hp' : g.partner (s, d) = (s, c) := by rw [← hpd, g.partner_partner]
        have hv : g.vertexMap (s, d) = σ⁻¹ := by rw [← hpd, g.vertexMap_partner]
        rw [hv, hp', Equiv.Perm.inv_def, (Equiv.symm_apply_eq _).2 hσa.symm,
          (Equiv.symm_apply_eq _).2 hσb.symm, (Equiv.symm_apply_eq _).2 hσc.symm] at h1
        rw [hv, Equiv.Perm.inv_def] at hy'
        have hA' := (h.spanRegion_inter_spanRegion he hca hcb hda hdb hdc).subset
          ⟨h1.subset (mem_image_of_mem _ hyf), hy'⟩
        obtain ⟨z, hz, e''⟩ := (show permPoint σ.symm '' A = A by
          rw [image_permPoint_spanArc, (Equiv.symm_apply_eq _).2 hσa.symm,
            (Equiv.symm_apply_eq _).2 hσb.symm]).superset hA'
        exact absurd ((permPoint σ.symm).injective e'' ▸ hz) hyA
  · have h1 := image_mk_permPoint (g := g) (t := s) (h.spanRegion_subset he hca hcb)
    rw [h.image_spanRegion he hca hcb, hps, hσa, hσb, hσc] at h1
    exact h1
  · have h1 := image_mk_permPoint (g := g) (t := s) (S := Rc ∩ (A ∪ Rc ∩ Q.faceSides s true))
      (inter_subset_left.trans (h.spanRegion_subset he hca hcb))
    have h2 : permPoint σ '' (Rc ∩ (A ∪ Rc ∩ Q.faceSides s true)) =
        Rd ∩ (A ∪ Rd ∩ Q.faceSides s true) :=
      h.image_rim he hca hcb hps hσa hσb hσc
    rw [h2, hps] at h1
    exact h1

/-- **The balls over the intervals of the class make a ball.** -/
theorem exists_isBallPair_blocks [Finite τ] (hM : TopManifold.IsClosedManifold 3 g.space)
    (k : ∀ x : {x : τ × Fin 4 × Fin 4 // g.endPair x = e}, (F x.1.1).index)
    (hkc : ∀ x, (F x.1.1).colour (k x) = false)
    (hk : ∀ x, ∀ p ∈ Point.edgeSpan N x.1.2.1 x.1.2.2 i j,
      (F x.1.1).part (k x) = Q.dual.boundaryPart x.1.1 p) :
    ∃ R, IsBallPair (EuclideanSpace ℝ (Fin 3))
      (⋃ x, (fun y => Quot.mk g.Glued ⟨x.1.1, y⟩) '' (F x.1.1).block (k x)) R := by
  have : T2Space g.space := hM.2.1
  have hrev := g.hasNoReversedEdge_of_isClosedManifold hM
  let mk : τ → (stdSimplex ℝ (Fin 4)) → g.space := fun s y => Quot.mk g.Glued ⟨s, y⟩
  have hmk : ∀ s, Continuous (mk s) := fun s => continuous_quot_mk.comp continuous_sigmaMk
  have hpart := h.spanRegion_subset_part_choice hk
  have hblock := fun x f h1 h2 => (hpart x f h1 h2).trans ((F _).part_subset_block _)
  let X : EdgeSide g e → {x : τ × Fin 4 × Fin 4 // g.endPair x = e} := fun w =>
    ⟨(w.1.1, w.1.2.1, w.1.2.2.1), w.2.1⟩
  let R : EdgeSide g e → Set (stdSimplex ℝ (Fin 4)) := fun w =>
    Q.spanRegion w.1.1 w.1.2.1 w.1.2.2.1 i j w.1.2.2.2
  let rim : EdgeSide g e → Set (stdSimplex ℝ (Fin 4)) := fun w =>
    spanArc N w.1.2.1 w.1.2.2.1 i j ∪ R w ∩ Q.faceSides w.1.1 true
  have hR : ∀ w, R w ⊆ (F w.1.1).block (k (X w)) := fun w => hblock (X w) _ w.2.2.1 w.2.2.2
  obtain ⟨⟨t₀, a₀, b₀⟩, he₀⟩ := g.exists_endPair e
  obtain ⟨c₀, hca₀, hcb₀⟩ := (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a₀ b₀
  have : Nonempty (EdgeSide g e) := ⟨⟨(t₀, a₀, b₀, c₀), he₀, hca₀, hcb₀⟩⟩
  by_cases hdeg : ∃ w, across w = h.beside w
  · -- one ball folded round the segment
    obtain ⟨⟨⟨s, a, b, c⟩, he, hca, hcb⟩, hw⟩ := hdeg
    obtain ⟨hda, hdb, hdc, -, hall⟩ := otherCorner_spec a b c (h.ne s a b he) hca hcb
    have e' := congrArg Subtype.val hw
    simp only [across, beside, Prod.mk.injEq] at e'
    exact h.exists_isBallPair_fold hM hkc hk he hca hcb hda hdb hdc hall e'.1 e'.2.1 e'.2.2.1
      e'.2.2.2
  -- a ring
  push Not at hdeg
  have hinjK : ∀ x, InjOn (mk x.1.1) ((F x.1.1).block (k x)) :=
    h.injOn_block_choice hrev hkc hk (h.false_of_glued_beside hdeg)
  obtain ⟨T, hT⟩ := exists_isBallPair_of_ring
    (B := fun w => mk w.1.1 '' (F w.1.1).block (k (X w))) (D := fun w => mk w.1.1 '' R w)
    (C := fun w => mk w.1.1 '' (R w ∩ rim w))
    (A := mk t₀ '' spanArc N a₀ b₀ i j)
    (E := mk t₀ '' (spanArc N a₀ b₀ i j ∩ (spanArc N a₀ b₀ i j ∩ spanEnds N b₀ i j)))
    hM h.involutive_beside involutive_across h.beside_ne across_ne hdeg h.eq_univ_of_closed
    (fun w => ⟨_, isBallPair_image_of_injOn ((F _).isBallPair_block _) (hmk _).continuousOn
      (hinjK (X w)), image_mono fun z hz => ⟨hR w hz, .inl (hpart (X w) _ w.2.2.1 w.2.2.2 hz)⟩⟩)
    (fun w => rfl)
    (fun w => isBallPair_image_of_injOn (h.isBallPair_spanRegion w.2.1 w.2.2.1 w.2.2.2)
      (hmk _).continuousOn ((hinjK (X w)).mono (hR w)))
    (isBallPair_image_of_injOn (isBallPair_spanArc (h.ne _ _ _ he₀) h.one_le h.le h.le_order)
      (hmk _).continuousOn ((hinjK ⟨_, he₀⟩).mono
        ((h.spanArc_subset he₀ hca₀ hcb₀).trans (hblock ⟨_, he₀⟩ c₀ hca₀ hcb₀))))
    (fun w => (image_mk_spanArc w.2.1 he₀).subset.trans (image_mono
      (subset_inter (h.spanArc_subset w.2.1 w.2.2.1 w.2.2.2) subset_union_left)))
    (fun w => by
      show mk _ '' Q.spanRegion _ _ _ i j _ = _
      rw [show Q.spanRegion (across w).1.1 (across w).1.2.1 (across w).1.2.2.1 i j
        (across w).1.2.2.2 = _ from (h.image_spanRegion w.2.1 w.2.2.1 w.2.2.2).symm]
      exact image_mk_permPoint (h.spanRegion_subset w.2.1 w.2.2.1 w.2.2.2))
    (fun w => image_mono (hR w))
    (fun w => by
      show mk w.1.1 '' R w ∩ mk w.1.1 '' R (h.beside w) = _
      rw [← (hinjK (X w) : InjOn (mk w.1.1) ((F w.1.1).block (k (X w)))).image_inter (hR w)
          (hR (h.beside w)),
        show R w ∩ R (h.beside w) = spanArc N w.1.2.1 w.1.2.2.1 i j from
          h.spanRegion_inter_spanRegion w.2.1 w.2.2.1 w.2.2.2 (h.beside w).2.2.1
            (h.beside w).2.2.2 (otherCorner_spec _ _ _ (h.ne _ _ _ w.2.1) w.2.2.1 w.2.2.2).2.2.1]
      exact image_mk_spanArc he₀ w.2.1)
    (h.inter_image_block_subset hrev hkc hk he₀)
  refine ⟨T, ?_⟩
  have hB : (⋃ x, mk x.1.1 '' (F x.1.1).block (k x)) =
      ⋃ w, mk w.1.1 '' (F w.1.1).block (k (X w)) := by
    refine subset_antisymm (iUnion_subset fun x => ?_) (iUnion_subset fun w =>
      subset_iUnion (fun x => mk x.1.1 '' (F x.1.1).block (k x)) (X w))
    obtain ⟨⟨s, a, b⟩, hx⟩ := x
    obtain ⟨c, hca, hcb⟩ := (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a b
    exact subset_iUnion (fun w => mk w.1.1 '' (F w.1.1).block (k (X w)))
      ⟨(s, a, b, c), hx, hca, hcb⟩
  show IsBallPair (EuclideanSpace ℝ (Fin 3)) (⋃ x, mk x.1.1 '' (F x.1.1).block (k x)) T
  rw [hB]
  exact hT

end State.IsSpan

end NormalSurfaces
