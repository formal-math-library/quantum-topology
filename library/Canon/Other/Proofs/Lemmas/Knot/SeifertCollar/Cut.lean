import Canon.Other.Proofs.Lemmas.Knot.Exterior.Abelianization
import Canon.Other.Proofs.Lemmas.Knot.SeifertDuality.Sides
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.PointAtInfinity
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutPresentation
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.HurewiczReduced

/-!
# The complement of a knot cut along a Seifert surface

The collar of a Seifert surface and the complement of the surface form a cut of the complement of
the link. The sides of the collar have the homology of the surface, and the two side maps of the
cut are the two push-offs. For a knot it follows that the difference of the push-offs is onto the
first homology of the complement of the surface, and that the Alexander module is presented by
the pencil of the two push-offs.

## Main results

* `Canon.SeifertSurface.eventually_surjective_sideClass_sub`
* `Canon.SeifertSurface.eventually_exists_fittingIdeal_eq_span_det`
-/

noncomputable section

open scoped Topology unitInterval LaurentPolynomial
open Set Filter Topology LaurentPolynomial Matrix

namespace Canon

section Slice

variable {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] {J : Set ℝ} {n : ℕ}

/-- The segment between two values in a convex set of reals, as a continuous family. -/
private def segmentMap (hJ : Convex ℝ J) {A : Type} [TopologicalSpace A] (f g : C(A, ↥J)) :
    C(I × A, ↥J) :=
  ⟨fun q ↦ ⟨(1 - (q.1 : ℝ)) * f q.2 + q.1 * g q.2,
    hJ (f q.2).2 (g q.2).2 (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel _ _)⟩, by fun_prop⟩

/-- In a product with a convex set of reals all slices induce the same map, and that map is an
isomorphism of homology. -/
theorem bijective_reducedMap_slice (hJ : Convex ℝ J) (h : Z × ↥J ≃ₜ W) (r : ↥J) (f : C(Z, W))
    (hf : ∀ z, f z = h (z, r)) :
    Function.Bijective (reducedMap f n) ∧ ∀ (r' : ↥J) (g : C(Z, W)), (∀ z, g z = h (z, r')) →
      reducedMap g n = reducedMap f n := by
  let back : C(W, Z) := ⟨fun w ↦ (h.symm w).1, continuous_fst.comp h.symm.continuous⟩
  refine ⟨(reducedEquivOfHomotopyEquiv (⟨f, back, ⟨⟨ContinuousMap.mk
    (fun q : I × Z ↦ q.2), fun z ↦ ?_, fun z ↦ rfl⟩⟩, ⟨⟨⟨fun q : I × W ↦ h ((h.symm q.2).1,
      segmentMap hJ (ContinuousMap.const W r)
        ⟨fun w ↦ (h.symm w).2, continuous_snd.comp h.symm.continuous⟩ q), ?_⟩,
      fun w ↦ ?_, fun w ↦ ?_⟩⟩⟩ : ContinuousMap.HomotopyEquiv Z W) n).bijective, fun r' g hg ↦ ?_⟩
  · show z = (h.symm (f z)).1
    rw [hf, h.symm_apply_apply]
  · exact h.continuous.comp ((continuous_fst.comp (h.symm.continuous.comp continuous_snd)).prodMk
      (ContinuousMap.continuous _))
  · refine Eq.trans ?_ (hf _).symm
    exact congrArg (fun t ↦ h (_, t)) (Subtype.ext (by simp [segmentMap]))
  · refine Eq.trans ?_ (h.apply_symm_apply w)
    exact congrArg (fun t ↦ h (_, t)) (Subtype.ext (by simp [segmentMap]))
  · refine reducedMap_eq_of_homotopic ⟨⟨⟨fun q : I × Z ↦ h (q.2,
      segmentMap hJ (ContinuousMap.const Z r') (ContinuousMap.const Z r) q),
      h.continuous.comp (continuous_snd.prodMk (ContinuousMap.continuous _))⟩,
      fun z ↦ ?_, fun z ↦ ?_⟩⟩
    · refine Eq.trans ?_ (hg z).symm
      exact congrArg (fun t ↦ h (_, t)) (Subtype.ext (by simp [segmentMap]))
    · refine Eq.trans ?_ (hf z).symm
      exact congrArg (fun t ↦ h (_, t)) (Subtype.ext (by simp [segmentMap]))

end Slice

/-- In the complement of a knot in space the abelianised group at any point is cyclic. -/
theorem Knot.exists_zpowers_complement (K : Knot) (z : ↥K.1.complement) :
    ∃ g : FundamentalGroup ↥K.1.complement z, Subgroup.zpowers (Abelianization.of g) = ⊤ := by
  obtain ⟨e⟩ := K.nonempty_abelianization_mulEquiv (K.1.complementMap z)
  let φ := ((MulEquiv.ofBijective _ (K.1.bijective_map_complementMap z)).abelianizationCongr).trans e
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (φ.symm (Multiplicative.ofAdd 1))
  refine ⟨g, eq_top_iff.2 fun a _ ↦ ⟨(φ a).toAdd, φ.injective ?_⟩⟩
  show φ (Abelianization.of g ^ _) = φ a
  rw [map_zpow, show Abelianization.of g = φ.symm (Multiplicative.ofAdd 1) from hg,
    MulEquiv.apply_symm_apply, ← ofAdd_zsmul, zsmul_one]
  simp

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L) {δ a b : ℝ}

/-- Euclidean three-space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The part of the collar of the surface over an interval of amounts, in the complement of the
link. -/
def collarPart (a b : ℝ) : Set ↥L.complement :=
  Subtype.val ⁻¹' ((fun q : Space × ℝ => F.pushOff q.2 q.1) '' ((F.carrier \ L.image) ×ˢ Ioo a b))

variable (hinj : InjOn (fun q : Space × ℝ => F.pushOff q.2 q.1) (F.carrier ×ˢ Ioo (-δ) δ))
  (hemb : IsOpenEmbedding fun q : ↥(F.carrier \ L.image) × ↥(Ioo (-δ) δ) =>
    F.pushOff q.2 (q.1 : Space))

include hemb in
/-- A part of the collar is open. -/
lemma isOpen_collarPart (hsub : Ioo a b ⊆ Ioo (-δ) δ) : IsOpen (F.collarPart a b) := by
  refine IsOpen.preimage continuous_subtype_val ?_
  rw [show (fun q : Space × ℝ => F.pushOff q.2 q.1) '' ((F.carrier \ L.image) ×ˢ Ioo a b) =
      (fun q : ↥(F.carrier \ L.image) × ↥(Ioo (-δ) δ) => F.pushOff q.2 (q.1 : Space)) ''
        (Prod.snd ⁻¹' (Subtype.val ⁻¹' Ioo a b)) from ?_]
  · exact hemb.isOpenMap _ ((isOpen_Ioo.preimage continuous_subtype_val).preimage continuous_snd)
  ext y
  constructor
  · rintro ⟨q, ⟨hq, hs⟩, rfl⟩
    exact ⟨(⟨q.1, hq⟩, ⟨q.2, hsub hs⟩), hs, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(q.1.1, q.2.1), ⟨q.1.2, hq⟩, rfl⟩

/-- The complement of the link cut along the surface: the complement of the surface, the collar,
and its positive and negative sides. -/
def cut (hδ : 0 < δ) : CyclicCut ↥L.complement where
  M := Subtype.val ⁻¹' F.carrierᶜ
  N := F.collarPart (-δ) δ
  P := F.collarPart 0 δ
  Q := F.collarPart (-δ) 0
  isOpen_M := F.isCompact.isClosed.isOpen_compl.preimage continuous_subtype_val
  isOpen_N := F.isOpen_collarPart hemb subset_rfl
  isOpen_P := F.isOpen_collarPart hemb (Ioo_subset_Ioo_left (by linarith))
  isOpen_Q := F.isOpen_collarPart hemb (Ioo_subset_Ioo_right hδ.le)
  union_eq := eq_univ_iff_forall.2 fun y ↦ by
    by_cases hy : (y : Space) ∈ F.carrier
    · exact Or.inr ⟨(y, 0), ⟨⟨hy, y.2⟩, by linarith, hδ⟩, by simp [pushOff]⟩
    · exact Or.inl hy
  inter_eq := by
    rw [collarPart, collarPart, collarPart, inter_comm, ← preimage_inter, ← sdiff_eq,
      F.image_collar_diff_carrier hinj, preimage_union]
  disjoint := (F.disjoint_collar_sides hinj).preimage _

include hinj in
/-- The push-off by an amount in a part of the collar, as a map into that part. -/
def collarSlice (hsub : Ioo a b ⊆ Ioo (-δ) δ) {s : ℝ} (hs : s ∈ Ioo a b) :
    C(↥(F.carrier \ L.image), ↥(F.collarPart a b)) :=
  ⟨fun p ↦ ⟨⟨F.pushOff s p, F.pushOff_notMem_image hinj p.2 (hsub hs)⟩,
    ⟨(p, s), ⟨p.2, hs⟩, rfl⟩⟩,
    (((F.pushOffMap s).continuous.comp F.interiorInclusion.continuous).subtype_mk _).subtype_mk _⟩

/-- The map from the product with an interval onto a part of the collar. -/
def collarMap (hsub : Ioo a b ⊆ Ioo (-δ) δ)
    (q : ↥(F.carrier \ L.image) × ↥(Ioo a b)) : ↥(F.collarPart a b) :=
  F.collarSlice hinj hsub q.2.2 q.1

include hemb in
/-- A part of the collar is the product of the surface less the link with the interval. -/
theorem isHomeomorph_collarMap (hsub : Ioo a b ⊆ Ioo (-δ) δ) :
    IsHomeomorph (F.collarMap hinj hsub) := by
  have hcomp : IsEmbedding fun q ↦ ((F.collarMap hinj hsub q : ↥L.complement) : Space) :=
    hemb.isEmbedding.comp
      (IsEmbedding.id.prodMap (IsEmbedding.inclusion hsub))
  refine isHomeomorph_iff_isEmbedding_surjective.2
    ⟨IsEmbedding.of_comp (f := F.collarMap hinj hsub)
      (g := fun y : ↥(F.collarPart a b) ↦ ((y : ↥L.complement) : Space)) ?_ (by fun_prop) hcomp,
      fun y ↦ ?_⟩
  · exact (((F.continuous_pushOff.comp
      (f := fun q : ↥(F.carrier \ L.image) × ↥(Ioo a b) ↦ (F.interiorInclusion q.1, (q.2 : ℝ)))
        (by fun_prop)).subtype_mk _).subtype_mk _)
  · obtain ⟨q, ⟨hp, hs⟩, hy⟩ := y.2
    exact ⟨(⟨q.1, hp⟩, ⟨q.2, hs⟩), Subtype.ext (Subtype.ext hy)⟩

include hemb in
/-- Every slice of a part of the collar carries the homology of the surface less the link, and
all slices carry it in the same way. -/
theorem bijective_reducedMap_collarSlice (n : ℕ) (hsub : Ioo a b ⊆ Ioo (-δ) δ) {s : ℝ}
    (hs : s ∈ Ioo a b) :
    Function.Bijective (reducedMap (F.collarSlice hinj hsub hs) n) ∧
      ∀ {r : ℝ} (hr : r ∈ Ioo a b),
        reducedMap (F.collarSlice hinj hsub hr) n = reducedMap (F.collarSlice hinj hsub hs) n := by
  obtain ⟨h₁, h₂⟩ := bijective_reducedMap_slice (n := n) (convex_Ioo a b)
    (F.isHomeomorph_collarMap hinj hemb hsub).homeomorph ⟨s, hs⟩
    (F.collarSlice hinj hsub hs) fun _ ↦ rfl
  exact ⟨h₁, fun {r} hr ↦ h₂ ⟨r, hr⟩ _ fun _ ↦ rfl⟩

include hinj in
/-- A slice of a side followed by the inclusion in the collar is a slice of the collar. -/
theorem reducedMap_inclusion_collarSlice (n : ℕ) (hsub : Ioo a b ⊆ Ioo (-δ) δ) {s : ℝ}
    (hs : s ∈ Ioo a b) (hincl : F.collarPart a b ⊆ F.collarPart (-δ) δ)
    (h : ReducedHomology ↥(F.carrier \ L.image) n) :
    reducedMap (ContinuousMap.inclusion hincl) n (reducedMap (F.collarSlice hinj hsub hs) n h) =
      reducedMap (F.collarSlice hinj subset_rfl (hsub hs)) n h := by
  rw [← reducedMap_comp]
  rfl

include hinj hemb in
/-- A side of the collar has the homology of the collar. -/
theorem bijective_reducedMap_inclusion_collarPart (n : ℕ) (hsub : Ioo a b ⊆ Ioo (-δ) δ) {s : ℝ}
    (hs : s ∈ Ioo a b) (hincl : F.collarPart a b ⊆ F.collarPart (-δ) δ) :
    Function.Bijective (reducedMap (ContinuousMap.inclusion hincl) n) := by
  refine (Function.Bijective.of_comp_iff _
    (F.bijective_reducedMap_collarSlice hinj hemb n hsub hs).1).1 ?_
  rw [show reducedMap (ContinuousMap.inclusion hincl) n ∘
      reducedMap (F.collarSlice hinj hsub hs) n =
        reducedMap (F.collarSlice hinj subset_rfl (hsub hs)) n from
    funext (F.reducedMap_inclusion_collarSlice hinj n hsub hs hincl)]
  exact (F.bijective_reducedMap_collarSlice hinj hemb n subset_rfl (hsub hs)).1

/-- A part of the collar is path connected. -/
theorem pathConnectedSpace_collarPart (hab : a < b)
    (hsub : Ioo a b ⊆ Ioo (-δ) δ) (hemb' : IsHomeomorph (F.collarMap hinj hsub)) :
    PathConnectedSpace ↥(F.collarPart a b) := by
  have : PathConnectedSpace ↥(F.carrier \ L.image) :=
    isPathConnected_iff_pathConnectedSpace.1 F.isPathConnected_interior
  have : PathConnectedSpace ↥(Ioo a b) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_Ioo a b).isPathConnected (nonempty_Ioo.2 hab))
  exact hemb'.surjective.pathConnectedSpace hemb'.continuous

/-- The complement of the surface as the piece of the cut. -/
def complEquiv : ↥F.carrierᶜ ≃ₜ ↥(Subtype.val ⁻¹' F.carrierᶜ : Set ↥L.complement) where
  toFun y := ⟨F.toLinkComplement y, y.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := F.toLinkComplement.continuous.subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- A homeomorphism induces an isomorphism of reduced homology. -/
private lemma bijective_reducedMap_homeomorph {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) (n : ℕ) : Function.Bijective (reducedMap (e : C(A, B)) n) :=
  (reducedEquivOfHomotopyEquiv e.toHomotopyEquiv n).bijective

/-- For a knot and all small `s`, with the cut along the surface: the classes of the surface are
those of the collar, the classes of the complement of the surface are those of its piece, and
under these the side maps of the cut are the push-offs by `s` and `-s`. -/
theorem exists_cut_identification {s : ℝ} (hs : s ∈ Ioo 0 δ) (hδ : 0 < δ)
    (hpos : ∀ p ∈ F.carrier, F.pushOff s p ∉ F.carrier)
    (hneg : ∀ p ∈ F.carrier, F.pushOff (-s) p ∉ F.carrier) (x : F.carrier) (y : ↥F.carrierᶜ)
    (hP : Function.Bijective
      (reducedMap (ContinuousMap.inclusion (F.cut hinj hemb hδ).P_subset_N) (0 + 1)))
    (hQ : Function.Bijective
      (reducedMap (ContinuousMap.inclusion (F.cut hinj hemb hδ).Q_subset_N) (0 + 1))) :
    ∃ (iN : AbelianizedFundamentalGroup F.carrier x ≃+ ReducedHomology (F.cut hinj hemb hδ).N (0 + 1))
      (iM : AbelianizedFundamentalGroup ↥F.carrierᶜ y ≃+ ReducedHomology (F.cut hinj hemb hδ).M (0 + 1)),
      (∀ c, iM (F.sideClass s hpos x y c) = (F.cut hinj hemb hδ).sideP hP (iN c)) ∧
        ∀ c, iM (F.sideClass (-s) hneg x y c) = (F.cut hinj hemb hδ).sideQ hQ (iN c) := by
  have := F.pathConnectedSpace_compl
  have : PathConnectedSpace ↥(F.carrier \ L.image) :=
    isPathConnected_iff_pathConnectedSpace.1 F.isPathConnected_interior
  have := F.pathConnectedSpace_carrier
  let x₀ : ↥(F.carrier \ L.image) := PathConnectedSpace.nonempty.some
  -- the surface is its interior, and that is the collar
  have hsubN : Ioo (-δ) δ ⊆ Ioo (-δ) δ := subset_rfl
  have hsubP : Ioo 0 δ ⊆ Ioo (-δ) δ := Ioo_subset_Ioo_left (by linarith)
  have hsubQ : Ioo (-δ) 0 ⊆ Ioo (-δ) δ := Ioo_subset_Ioo_right hδ.le
  have hs' : -s ∈ Ioo (-δ) 0 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  let jN : C(↥(F.carrier \ L.image), ↥(F.cut hinj hemb hδ).N) :=
    F.collarSlice hinj hsubN (hsubP hs)
  let iF : AbelianizedFundamentalGroup ↥(F.carrier \ L.image) x₀ ≃+ AbelianizedFundamentalGroup F.carrier x :=
    (AddEquiv.ofBijective _ (F.bijective_map_interiorInclusion x₀)).trans
      (AbelianizedFundamentalGroup.conj (PathConnectedSpace.somePath (F.interiorInclusion x₀) x))
  let iN : AbelianizedFundamentalGroup F.carrier x ≃+ ReducedHomology (F.cut hinj hemb hδ).N (0 + 1) :=
    iF.symm.trans ((AddEquiv.ofBijective _ (bijective_toReducedHomology x₀)).trans
      (AddEquiv.ofBijective (reducedMap jN (0 + 1))
        (F.bijective_reducedMap_collarSlice hinj hemb (0 + 1) hsubN (hsubP hs)).1))
  let iM : AbelianizedFundamentalGroup ↥F.carrierᶜ y ≃+ ReducedHomology (F.cut hinj hemb hδ).M (0 + 1) :=
    (AddEquiv.ofBijective _ (bijective_toReducedHomology y)).trans
      (AddEquiv.ofBijective _ (bijective_reducedMap_homeomorph F.complEquiv (0 + 1)))
  -- one side at a time
  have key : ∀ {a b : ℝ} {r : ℝ} (hsub : Ioo a b ⊆ Ioo (-δ) δ) (hr : r ∈ Ioo a b)
      (hr' : ∀ p ∈ F.carrier, F.pushOff r p ∉ F.carrier)
      (hN : F.collarPart a b ⊆ (F.cut hinj hemb hδ).N)
      (hM : F.collarPart a b ⊆ (F.cut hinj hemb hδ).M)
      (hb : Function.Bijective (reducedMap (ContinuousMap.inclusion hN) (0 + 1)))
      (c : AbelianizedFundamentalGroup F.carrier x),
      iM (F.sideClass r hr' x y c) = reducedMap (ContinuousMap.inclusion hM) (0 + 1)
        ((AddEquiv.ofBijective _ hb).symm (iN c)) := by
    intro a b r hsub hr hr' hN hM hb c
    obtain ⟨c', rfl⟩ := iF.surjective c
    have h₁ : (AddEquiv.ofBijective _ hb).symm (iN (iF c')) =
        reducedMap (F.collarSlice hinj hsub hr) (0 + 1) (toReducedHomology x₀ c') := by
      rw [AddEquiv.symm_apply_eq, AddEquiv.ofBijective_apply]
      refine Eq.trans ?_ (F.reducedMap_inclusion_collarSlice hinj (0 + 1) hsub hr hN _).symm
      rw [(F.bijective_reducedMap_collarSlice hinj hemb (0 + 1) subset_rfl (hsubP hs)).2 (hsub hr)]
      rw [show iN (iF c') = reducedMap jN (0 + 1) (toReducedHomology x₀ (iF.symm (iF c'))) from rfl,
        iF.symm_apply_apply]
      rfl
    have h₂ : toReducedHomology y (F.sideClass r hr' x y (iF c')) =
        reducedMap ((F.side r hr').comp F.interiorInclusion) (0 + 1)
          (toReducedHomology x₀ c') := by
      simp only [iF, AddEquiv.trans_apply, AddEquiv.ofBijective_apply]
      rw [F.sideClass_conj hr', F.sideClass_eq hr' (PathConnectedSpace.somePath _ y),
        toReducedHomology_conj, reducedMap_comp, reducedMap_toReducedHomology,
        reducedMap_toReducedHomology]
    refine (congrArg (reducedMap _ (0 + 1)) h₂).trans (((reducedMap_comp _ _ _).symm.trans ?_).trans
      ((reducedMap_comp _ _ _).trans (congrArg (reducedMap _ (0 + 1)) h₁.symm)))
    rfl
  exact ⟨iN, iM, key hsubP hs hpos _ _ hP, key hsubQ hs' hneg _ _ hQ⟩

/-- The pieces of the cut are path connected and the sides carry the homology of the collar. -/
theorem cut_properties (hδ : 0 < δ) :
    PathConnectedSpace (F.cut hinj hemb hδ).M ∧ PathConnectedSpace (F.cut hinj hemb hδ).N ∧
      PathConnectedSpace (F.cut hinj hemb hδ).P ∧ PathConnectedSpace (F.cut hinj hemb hδ).Q ∧
        Function.Bijective
          (reducedMap (ContinuousMap.inclusion (F.cut hinj hemb hδ).P_subset_N) (0 + 1)) ∧
        Function.Bijective
          (reducedMap (ContinuousMap.inclusion (F.cut hinj hemb hδ).Q_subset_N) (0 + 1)) := by
  have hP : Ioo 0 δ ⊆ Ioo (-δ) δ := Ioo_subset_Ioo_left (by linarith)
  have hQ : Ioo (-δ) 0 ⊆ Ioo (-δ) δ := Ioo_subset_Ioo_right hδ.le
  have := F.pathConnectedSpace_compl
  refine ⟨F.complEquiv.surjective.pathConnectedSpace F.complEquiv.continuous,
    F.pathConnectedSpace_collarPart hinj (by linarith) subset_rfl
      (F.isHomeomorph_collarMap hinj hemb _),
    F.pathConnectedSpace_collarPart hinj hδ hP (F.isHomeomorph_collarMap hinj hemb _),
    F.pathConnectedSpace_collarPart hinj (by linarith) hQ
      (F.isHomeomorph_collarMap hinj hemb _),
    F.bijective_reducedMap_inclusion_collarPart hinj hemb _ hP (s := δ / 2)
      ⟨by linarith, by linarith⟩ _,
    F.bijective_reducedMap_inclusion_collarPart hinj hemb _ hQ (s := -(δ / 2))
      ⟨by linarith, by linarith⟩ _⟩

variable {K : Knot} (G : SeifertSurface K.1)

/-- For all small `s` the difference of the two push-offs of a Seifert surface of a knot is onto
the first homology of the complement of the surface. -/
theorem eventually_surjective_sideClass_sub :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (hpos : ∀ p ∈ G.carrier, G.pushOff s p ∉ G.carrier)
      (hneg : ∀ p ∈ G.carrier, G.pushOff (-s) p ∉ G.carrier) (x : G.carrier) (y : ↥G.carrierᶜ),
      Function.Surjective (G.sideClass s hpos x y - G.sideClass (-s) hneg x y) := by
  obtain ⟨δ, ⟨hinj, hemb⟩, hδ⟩ := (G.eventually_collar.and self_mem_nhdsWithin).exists
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs hpos hneg x y
  obtain ⟨hM, hN, hP₀, hQ₀, hP, hQ⟩ := G.cut_properties hinj hemb hδ
  obtain ⟨iN, iM, h₁, h₂⟩ := G.exists_cut_identification hinj hemb hs hδ hpos hneg x y hP hQ
  let z := G.toLinkComplement y
  have := isPathConnected_iff_pathConnectedSpace.1 K.1.isPathConnected_complement
  obtain ⟨g, hg⟩ := K.exists_zpowers_complement z
  have hX : ∃ h : ReducedHomology ↥K.1.complement (0 + 1), ∀ u, ∃ k : ℤ, k • h = u := by
    refine ⟨toReducedHomology z (abelianizedClass g), fun u ↦ ?_⟩
    obtain ⟨w, rfl⟩ := (bijective_toReducedHomology z).2 u
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
      (hg ▸ Subgroup.mem_top (Additive.toMul w) : Additive.toMul w ∈ _)
    exact ⟨k, by rw [← map_zsmul]; exact congrArg _ (congrArg Additive.ofMul hk)⟩
  intro m
  obtain ⟨u, hu⟩ := (G.cut hinj hemb hδ).sideP_sub_sideQ_surjective hP hQ (Set.nonempty_coe_sort.1 hP₀.nonempty)
    (Set.nonempty_coe_sort.1 hQ₀.nonempty) hX (iM m)
  refine ⟨iN.symm u, iM.injective ?_⟩
  rw [AddMonoidHom.sub_apply, map_sub, h₁, h₂, AddEquiv.apply_symm_apply, ← hu,
    AddMonoidHom.sub_apply]

/-- For all small `s` the Fitting ideal of the Alexander module of the complement of a knot, at
some generator, is generated by the determinant of the pencil `A - T⁻¹ B` of the two push-offs of
a Seifert surface, in any bases. -/
theorem eventually_exists_fittingIdeal_eq_span_det :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (hpos : ∀ p ∈ G.carrier, G.pushOff s p ∉ G.carrier)
      (hneg : ∀ p ∈ G.carrier, G.pushOff (-s) p ∉ G.carrier) (x : G.carrier) (y : ↥G.carrierᶜ)
      {n : ℕ} (eF : (Fin n → ℤ) ≃+ AbelianizedFundamentalGroup G.carrier x)
      (eM : (Fin n → ℤ) ≃+ AbelianizedFundamentalGroup ↥G.carrierᶜ y),
      ∃ (z : ↥K.1.complement) (t : FundamentalGroup ↥K.1.complement z),
        Subgroup.zpowers (Abelianization.of t) = ⊤ ∧
          fittingIdeal ℤ[T;T⁻¹] (AlexanderModule t) = Ideal.span {(of fun i j ↦
            LaurentPolynomial.C (eM.symm (G.sideClass s hpos x y (eF (Pi.single i 1))) j) -
              T (-1) * LaurentPolynomial.C
                (eM.symm (G.sideClass (-s) hneg x y (eF (Pi.single i 1))) j) :
              Matrix (Fin n) (Fin n) ℤ[T;T⁻¹]).det} := by
  obtain ⟨δ, ⟨hinj, hemb⟩, hδ⟩ := (G.eventually_collar.and self_mem_nhdsWithin).exists
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs hpos hneg x y n eF eM
  obtain ⟨hM, hN, hP₀, hQ₀, hP, hQ⟩ := G.cut_properties hinj hemb hδ
  obtain ⟨iN, iM, h₁, h₂⟩ := G.exists_cut_identification hinj hemb hs hδ hpos hneg x y hP hQ
  let z := G.toLinkComplement y
  obtain ⟨t, ht, hfit⟩ := (G.cut hinj hemb hδ).exists_fittingIdeal_alexanderModule_eq hP hQ z
    (K.exists_zpowers_complement z) (eF.trans iN) (eM.trans iM)
  refine ⟨z, t, ht, hfit.trans ?_⟩
  congr 4
  funext i j
  simp only [AddEquiv.trans_apply, AddEquiv.symm_trans_apply, ← h₁, ← h₂,
    AddEquiv.symm_apply_apply]

end SeifertSurface

end Canon
