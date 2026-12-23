/-
The homomorphisms of skein modules induced by embeddings: existence, values, functoriality.
-/
import Canon.Skein.Functoriality
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Functoriality of the Kauffman bracket skein module

`Skein.SkeinModule.map o o' R A j` is, for a smooth injective orientation-preserving map `j`, the
map of the quotients given by `[L] ↦ [j(L)]`.  This file computes it on the classes of framed
links, and proves that it is the only linear map with these values, that it is functorial and
that it is invariant under smooth isotopies of embeddings.  `Skein.SkeinModule.unionRight`, the
map `[L] ↦ [j(L) ∪ L']` for a framed link `L'` outside the range of `j`, is defined as the linear
map with these values when such a map exists; it is shown to exist and is computed.

## Main results

* `Skein.FramedLink.coe_map`, `Skein.FramedLink.coe_union`, `Skein.FramedLink.coe_map_union`:
  underlying sets of images and of disjoint unions; `Skein.FramedLink.map_id`,
  `Skein.FramedLink.map_map`, `Skein.FramedLink.IsotopicB.map`.
* `Skein.SkeinModule.map_mk`, `Skein.SkeinModule.map_mk_of_coe_eq`: for a smooth injective
  orientation-preserving map `j`, the induced map sends `[L]` to `[j(L)]`.
* `Skein.SkeinModule.map_eq_of_forall_mk`: it is the only linear map with these values.
* `Skein.SkeinModule.map_eq_zero_of_not`: the value zero for the other maps.
* `Skein.SkeinModule.map_id`, `Skein.SkeinModule.map_comp`: functoriality.
* `Skein.SkeinModule.map_eq_of_family`: maps joined by a smooth family of embeddings induce the
  same homomorphism.
* `Skein.SkeinModule.mapEquiv`: the linear equivalence induced by an orientation-preserving
  diffeomorphism.
* `Skein.SkeinModule.exists_unionRight`, `Skein.SkeinModule.unionRight_mk`: the map
  `[L] ↦ [j(L) ∪ L']`.
* `Skein.SkeinModule.exists_bilinear_union`: the bilinear map `([L₁], [L₂]) ↦ [φ₁(L₁) ∪ φ₂(L₂)]`
  for two embeddings with disjoint ranges.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M'']
  [ChartedSpace H'' M'']

namespace FramedLink

/-! ### Images and unions of framed links -/

/-- The image of a framed link under the identity is the link itself. -/
theorem map_id [IsManifold I ∞ M] [T2Space M] (L : FramedLink I M) : (L.map id : FramedLink I M) =
    L := by
  unfold FramedLink.map
  rw [image_id]
  exact FramedLink.ofSet_coe L

/-- The image of the empty link is the empty link. -/
theorem map_empty [IsManifold I' ∞ M'] [IsManifold I ∞ M] [T2Space M] [T2Space M'] (j : M → M') :
    ((∅ : FramedLink I M).map j : FramedLink I' M') = ∅ := by
  unfold FramedLink.map
  rw [coe_empty, image_empty]
  exact FramedLink.ofSet_empty

/-- If the image of the framed link `L` under `j` has underlying set `j '' L`, then its image
under a second map `k` is the image of `L` under the composite `k ∘ j`. -/
theorem map_map [IsManifold I'' ∞ M''] [IsManifold I' ∞ M'] [T2Space M'] [T2Space M''] {j : M → M'}
    {L : FramedLink I M}
    (h : ((L.map j : FramedLink I' M') : Set M') = j '' (L : Set M)) (k : M' → M'') :
    ((L.map j : FramedLink I' M').map k : FramedLink I'' M'') = L.map (k ∘ j) := by
  unfold FramedLink.map at h ⊢
  rw [h, image_comp]

/-- The union of a framed link with the empty link is the link itself. -/
theorem union_empty [IsManifold I ∞ M] [T2Space M] (L : FramedLink I M) : L.union ∅ = L := by
  unfold FramedLink.union
  rw [coe_empty, Set.union_empty]
  exact FramedLink.ofSet_coe L

/-- The union of the empty link with a framed link is that link. -/
theorem empty_union [IsManifold I ∞ M] [T2Space M] (L : FramedLink I M) : (∅ : FramedLink I M).union
    L = L := by
  unfold FramedLink.union
  rw [coe_empty, Set.empty_union]
  exact FramedLink.ofSet_coe L

/-- The union of framed links does not depend on the order. -/
theorem union_comm [IsManifold I ∞ M] [T2Space M] (L L' : FramedLink I M) : L.union L' = L'.union
    L := by
  unfold FramedLink.union
  rw [Set.union_comm]

/-- The underlying set of the union of two disjoint framed links is the union of their
underlying sets. -/
theorem coe_union [IsManifold I ∞ M] [T2Space M] {L L' : FramedLink I M}
    (h : Disjoint (L : Set M) (L' : Set M)) :
    ((L.union L' : FramedLink I M) : Set M) = (L : Set M) ∪ (L' : Set M) := by
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  obtain ⟨m, c, hc, hLc⟩ := L'.exists_bands
  have hLb : (L : Set M) = bandSet b := hLb
  have hLc : (L' : Set M) = bandSet c := hLc
  exact FramedLink.coe_ofSet ⟨n + m, Fin.append b c, hb.append hc (by rw [← hLb, ← hLc]; exact h),
    by rw [bandSet_append, ← hLb, ← hLc]⟩

variable [IsManifold I ∞ M] [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- The underlying set of the image of a framed link under a smooth injective
orientation-preserving map is the image of its underlying set. -/
theorem coe_map [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) (L : FramedLink I M) :
    ((L.map j : FramedLink I' M') : Set M') = j '' (L : Set M) :=
  FramedLink.coe_ofSet_image hj hinj ho L

/-- For a smooth injective orientation-preserving map `j` and a framed link `L'` outside its
range, the underlying set of the union of the image of `L` with `L'` is `j '' L ∪ L'`. -/
theorem coe_map_union [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) (L : FramedLink I M) {L' : FramedLink I' M'}
    (hdisj : Disjoint (range j) (L' : Set M')) :
    (((L.map j : FramedLink I' M').union L' : FramedLink I' M') : Set M') =
      j '' (L : Set M) ∪ (L' : Set M') := by
  have h1 := coe_map hj hinj ho L
  rw [coe_union (by rw [h1]; exact hdisj.mono_left (image_subset_range _ _)), h1]

/-- A smooth injective orientation-preserving map sends isotopic framed links to isotopic framed
links. -/
theorem IsotopicB.map [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) {L L₁ : FramedLink I M} (h : L.IsotopicB L₁) :
    (L.map j : FramedLink I' M').IsotopicB (L₁.map j) := by
  obtain ⟨m, c, hc, hce⟩ := (∅ : FramedLink I' M').exists_bands
  have hce : (∅ : Set M') = bandSet c := hce
  refine FramedLink.IsotopicB.of_image_union hj hinj ho hc (by rw [← hce]; exact disjoint_empty _)
    h _ _ ?_ ?_
  · rw [coe_map hj hinj ho, ← hce, Set.union_empty]
  · rw [coe_map hj hinj ho, ← hce, Set.union_empty]

end FramedLink

namespace SkeinModule

variable [IsManifold I ∞ M] [IsManifold I' ∞ M'] [IsManifold I'' ∞ M'']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {o'' : Manifold.Orientation I'' M''} {R : Type*} [CommRing R] {A : Rˣ}

/-! ### The induced map and the characterised map -/

/-- **The induced homomorphism on classes.**  For a smooth injective orientation-preserving map
`j : M → M'`, the map `SkeinModule.map` sends the class of a framed link to the class of its
image. -/
theorem map_mk [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) (L : FramedLink I M) :
    map o o' R A j (mk o R A L) = mk o' R A (L.map j) := by
  unfold map
  rw [dif_pos ⟨hj, hinj, ho⟩]
  exact (lift_mk ..).trans (congrArg (mk o' R A)
    (SetLike.coe_injective (FramedLink.coe_ofSet_image hj hinj ho L).symm))

/-- Uniqueness: for a smooth injective orientation-preserving map `j`, a linear map sending the
class of every framed link `L` to the class of its image under `j` is `SkeinModule.map`. -/
theorem map_eq_of_forall_mk [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) {f : SkeinModule o R A →ₗ[R] SkeinModule o' R A}
    (hf : ∀ L : FramedLink I M, f (mk o R A L) = mk o' R A (L.map j)) :
    map o o' R A j = f :=
  hom_ext o R A fun L => (map_mk hj hinj ho L).trans (hf L).symm

/-- For a map `j` which is not a smooth injective orientation-preserving map, `SkeinModule.map`
is zero. -/
theorem map_eq_zero_of_not [T2Space M'] {j : M → M'}
    (h : ¬ (ContMDiff I I' ∞ j ∧ Injective j ∧ o.Preserves o' j)) :
    map o o' R A j = 0 := by
  unfold map
  rw [dif_neg h]

/-- If some linear map sends the class of every framed link `L` to the class of the union of its
image under `j` with `L'`, then `SkeinModule.unionRight` does. -/
theorem unionRight_mk_of_exists [T2Space M'] {j : M → M'} {L' : FramedLink I' M'}
    (h : ∃ f : SkeinModule o R A →ₗ[R] SkeinModule o' R A,
      ∀ L : FramedLink I M, f (mk o R A L) = mk o' R A ((L.map j).union L'))
    (L : FramedLink I M) :
    unionRight o o' R A j L' (mk o R A L) = mk o' R A ((L.map j).union L') := by
  unfold unionRight
  rw [dif_pos h]
  exact h.choose_spec L

/-! ### Existence for embeddings -/

/-- Existence of the map `[L] ↦ [j(L) ∪ L']`: for a smooth injective orientation-preserving map
`j : M → M'` and a framed link `L'` of `M'` disjoint from the range of `j`, some linear map sends
the class of every framed link `L` of `M` to the class of `j(L) ∪ L'`. -/
theorem exists_unionRight [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) (L' : FramedLink I' M') (hdisj : Disjoint (range j) (L' : Set M')) :
    ∃ f : SkeinModule o R A →ₗ[R] SkeinModule o' R A,
      ∀ L : FramedLink I M, f (mk o R A L) = mk o' R A ((L.map j).union L') := by
  obtain ⟨m, c, hc, hLc⟩ := L'.exists_bands
  have hLc : (L' : Set M') = bandSet c := hLc
  have hdisj' : Disjoint (range j) (bandSet c) := hLc ▸ hdisj
  have hcoe : ∀ L : FramedLink I M,
      (((L.map j : FramedLink I' M').union L' : FramedLink I' M') : Set M') =
        j '' (L : Set M) ∪ bandSet c := fun L => by
    rw [FramedLink.coe_map_union hj hinj ho L hdisj, hLc]
  refine ⟨lift o R A (fun L => mk o' R A ((L.map j).union L')) ?_ ?_ ?_, fun L => lift_mk ..⟩
  · intro L L₁ h
    exact mk_eq_of_isotopic o' R A
      (FramedLink.IsotopicB.of_image_union hj hinj ho hc hdisj' h _ _ (hcoe L) (hcoe L₁))
  · intro Lp L0 Li h
    exact mk_skeinTriple o' R A
      (h.of_image_union hj hinj ho hc hdisj' (hcoe Lp) (hcoe L0) (hcoe Li))
  · intro L L₁ h
    exact mk_trivialUnion o' R A (h.of_image_union hj hinj ho hdisj' (hcoe L) (hcoe L₁))

/-- For a smooth injective orientation-preserving map `j : M → M'` and a framed link `L'` of
`M'` disjoint from the range of `j`, the map `SkeinModule.unionRight` sends the class of a framed
link `L` to the class of `j(L) ∪ L'`. -/
theorem unionRight_mk [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) {L' : FramedLink I' M'} (hdisj : Disjoint (range j) (L' : Set M'))
    (L : FramedLink I M) :
    unionRight o o' R A j L' (mk o R A L) = mk o' R A ((L.map j).union L') :=
  unionRight_mk_of_exists (exists_unionRight hj hinj ho L' hdisj) L

/-- Relational form of `SkeinModule.map_mk`: for a smooth injective orientation-preserving map
`j : M → M'`, the induced map sends the class of a framed link `L` to the class of any framed link
of `M'` whose underlying set is `j '' L`. -/
theorem map_mk_of_coe_eq [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) {L : FramedLink I M} {L' : FramedLink I' M'}
    (hL' : (L' : Set M') = j '' (L : Set M)) :
    map o o' R A j (mk o R A L) = mk o' R A L' := by
  rw [map_mk hj hinj ho]
  exact congrArg (mk o' R A) (FramedLink.ext ((FramedLink.coe_map hj hinj ho L).trans hL'.symm))

/-- Relational form of `SkeinModule.unionRight_mk`: the map `[L] ↦ [j(L) ∪ L']` sends the class
of a framed link `L` to the class of any framed link of `M'` whose underlying set is
`j '' L ∪ L'`. -/
theorem unionRight_mk_of_coe_eq [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j)
    (ho : o.Preserves o' j) {L' : FramedLink I' M'} (hdisj : Disjoint (range j) (L' : Set M'))
    {L : FramedLink I M} {K : FramedLink I' M'}
    (hK : (K : Set M') = j '' (L : Set M) ∪ (L' : Set M')) :
    unionRight o o' R A j L' (mk o R A L) = mk o' R A K := by
  rw [unionRight_mk hj hinj ho hdisj]
  exact congrArg (mk o' R A)
    (FramedLink.ext ((FramedLink.coe_map_union hj hinj ho L hdisj).trans hK.symm))

/-! ### Functoriality -/

/-- The identity induces the identity of the skein module. -/
theorem map_id [T2Space M] : map o o R A id = LinearMap.id :=
  map_eq_of_forall_mk contMDiff_id injective_id (Manifold.Orientation.Preserves.id o) fun L => by
    rw [FramedLink.map_id]
    rfl

/-- The homomorphism induced by a composite of smooth injective orientation-preserving maps is
the composite of the induced homomorphisms. -/
theorem map_comp [T2Space M'] [T2Space M''] {j : M → M'} {k : M' → M''} (hk : ContMDiff I' I'' ∞ k)
    (hkinj : Injective k)
    (hko : o'.Preserves o'' k) (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) :
    map o o'' R A (k ∘ j) = (map o' o'' R A k).comp (map o o' R A j) :=
  map_eq_of_forall_mk (hk.comp hj) (hkinj.comp hinj)
    (fun x => (hko (j x)).comp (ho x) (hk.mdifferentiable (by simp) _)
      (hj.mdifferentiable (by simp) _)) fun L => by
    rw [LinearMap.comp_apply, map_mk hj hinj ho, map_mk hk hkinj hko,
      FramedLink.map_map (FramedLink.coe_map hj hinj ho L)]

/-- **Isotopy invariance.**  Let `G u : M → M'` be a family of maps such that `(u, x) ↦ G u x` is
smooth and such that `G u` is injective and preserves orientation for every `u` in `[0, 1]`.
Then `G 0` and `G 1` induce the same homomorphism of skein modules. -/
theorem map_eq_of_family [T2Space M'] {G : ℝ → M → M'}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ fun p : ℝ × M => G p.1 p.2)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, Injective (G u))
    (ho : ∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o' (G u)) :
    map o o' R A (G 0) = map o o' R A (G 1) := by
  have hGu : ∀ u, ContMDiff I I' ∞ (G u) := fun u =>
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨m, c, hc, hce⟩ := (∅ : FramedLink I' M').exists_bands
  have hce : (∅ : Set M') = bandSet c := hce
  refine hom_ext o R A fun L => ?_
  rw [map_mk (hGu 0) (hinj 0 h0) (ho 0 h0), map_mk (hGu 1) (hinj 1 h1) (ho 1 h1)]
  refine mk_eq_of_isotopic o' R A (FramedLink.BandIsotopic.isotopic
    (FramedLink.bandIsotopic_of_family_union hG hinj ho hc
      (fun u _ => by rw [← hce]; exact disjoint_empty _) L ?_ ?_))
  · rw [FramedLink.coe_map (hGu 0) (hinj 0 h0) (ho 0 h0), ← hce, Set.union_empty]
  · rw [FramedLink.coe_map (hGu 1) (hinj 1 h1) (ho 1 h1), ← hce, Set.union_empty]

/-- If `k` is a left inverse of `j`, both being smooth injective orientation-preserving maps,
then the homomorphism induced by `k` is a left inverse of the homomorphism induced by `j`. -/
theorem map_comp_map_of_leftInverse [T2Space M'] [T2Space M] {j : M → M'} {k : M' → M}
    (hk : ContMDiff I' I ∞ k)
    (hkinj : Injective k) (hko : o'.Preserves o k) (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j) (ho : o.Preserves o' j) (hkj : LeftInverse k j) :
    (map o' o R A k).comp (map o o' R A j) = LinearMap.id := by
  rw [← map_comp hk hkinj hko hj hinj ho]
  have h : k ∘ j = id := funext hkj
  rw [h, map_id]

/-- The linear equivalence of skein modules induced by an orientation-preserving
diffeomorphism: the induced homomorphism, with inverse the homomorphism induced by the inverse
diffeomorphism. -/
noncomputable def mapEquiv [T2Space M] [T2Space M'] (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (ho : o.Preserves o' Φ) :
    SkeinModule o R A ≃ₗ[R] SkeinModule o' R A :=
  LinearEquiv.ofLinearMap (map o o' R A Φ) (map o' o R A Φ.symm)
    (map_comp_map_of_leftInverse Φ.contMDiff Φ.injective ho Φ.symm.contMDiff Φ.symm.injective
      ho.diffeomorph_symm Φ.apply_symm_apply)
    (map_comp_map_of_leftInverse Φ.symm.contMDiff Φ.symm.injective ho.diffeomorph_symm
      Φ.contMDiff Φ.injective ho Φ.symm_apply_apply)

/-! ### Two embeddings with disjoint ranges -/

section Pairing

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂]
  [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] {o₂ : Manifold.Orientation I₂ M₂}

/-- For two smooth injective orientation-preserving maps `φ₁ : M → M'` and `φ₂ : M₂ → M'` with
disjoint ranges, and framed links `L₁` of `M` and `L₂` of `M₂`, the union of the images of `L₁`
and `L₂` has underlying set `φ₁ '' L₁ ∪ φ₂ '' L₂`. -/
theorem _root_.Skein.FramedLink.coe_map_union_map [T2Space M'] {φ₁ : M → M'} {φ₂ : M₂ → M'}
    (h₁ : ContMDiff I I' ∞ φ₁) (hinj₁ : Injective φ₁) (ho₁ : o.Preserves o' φ₁)
    (h₂ : ContMDiff I₂ I' ∞ φ₂) (hinj₂ : Injective φ₂) (ho₂ : o₂.Preserves o' φ₂)
    (hdisj : Disjoint (range φ₁) (range φ₂)) (L₁ : FramedLink I M) (L₂ : FramedLink I₂ M₂) :
    (((L₁.map φ₁ : FramedLink I' M').union (L₂.map φ₂) : FramedLink I' M') : Set M') =
      φ₁ '' (L₁ : Set M) ∪ φ₂ '' (L₂ : Set M₂) := by
  have e₂ := FramedLink.coe_map h₂ hinj₂ ho₂ L₂
  rw [FramedLink.coe_map_union h₁ hinj₁ ho₁ L₁
    (by rw [e₂]; exact hdisj.mono_right (image_subset_range _ _)), e₂]

/-- For two smooth injective orientation-preserving maps `φ₁ : M → M'` and `φ₂ : M₂ → M'` with
disjoint ranges, and framed links `L₁` of `M` and `L₂` of `M₂`, there is a framed link of `M'`
whose underlying set is `φ₁ '' L₁ ∪ φ₂ '' L₂`. -/
theorem _root_.Skein.FramedLink.exists_coe_eq_image_union_image [T2Space M'] {φ₁ : M → M'}
    {φ₂ : M₂ → M'}
    (h₁ : ContMDiff I I' ∞ φ₁) (hinj₁ : Injective φ₁) (ho₁ : o.Preserves o' φ₁)
    (h₂ : ContMDiff I₂ I' ∞ φ₂) (hinj₂ : Injective φ₂) (ho₂ : o₂.Preserves o' φ₂)
    (hdisj : Disjoint (range φ₁) (range φ₂)) (L₁ : FramedLink I M) (L₂ : FramedLink I₂ M₂) :
    ∃ L : FramedLink I' M', (L : Set M') = φ₁ '' (L₁ : Set M) ∪ φ₂ '' (L₂ : Set M₂) :=
  ⟨_, FramedLink.coe_map_union_map h₁ hinj₁ ho₁ h₂ hinj₂ ho₂ hdisj L₁ L₂⟩

/-- **The union pairing.**  For two smooth injective orientation-preserving maps `φ₁ : M → M'`
and `φ₂ : M₂ → M'` with disjoint ranges there is a bilinear map of skein modules sending the
classes of framed links `L₁` of `M` and `L₂` of `M₂` to the class of any framed link of `M'`
whose underlying set is `φ₁ '' L₁ ∪ φ₂ '' L₂`. -/
theorem exists_bilinear_union [T2Space M'] {φ₁ : M → M'} {φ₂ : M₂ → M'}
    (h₁ : ContMDiff I I' ∞ φ₁) (hinj₁ : Injective φ₁) (ho₁ : o.Preserves o' φ₁)
    (h₂ : ContMDiff I₂ I' ∞ φ₂) (hinj₂ : Injective φ₂) (ho₂ : o₂.Preserves o' φ₂)
    (hdisj : Disjoint (range φ₁) (range φ₂)) :
    ∃ B : SkeinModule o R A →ₗ[R] SkeinModule o₂ R A →ₗ[R] SkeinModule o' R A,
      ∀ (L₁ : FramedLink I M) (L₂ : FramedLink I₂ M₂) (L : FramedLink I' M'),
        (L : Set M') = φ₁ '' (L₁ : Set M) ∪ φ₂ '' (L₂ : Set M₂) →
          B (mk o R A L₁) (mk o₂ R A L₂) = mk o' R A L := by
  -- the fixed link `φ₁(L₁)` is outside the range of `φ₂`
  have hd₁ : ∀ L₁ : FramedLink I M,
      Disjoint (range φ₂) ((L₁.map φ₁ : FramedLink I' M') : Set M') := fun L₁ => by
    rw [FramedLink.coe_map h₁ hinj₁ ho₁ L₁]
    exact hdisj.symm.mono_right (image_subset_range _ _)
  -- the value of the pairing on two links
  have hval : ∀ (L₁ : FramedLink I M) (L₂ : FramedLink I₂ M₂),
      (((L₂.map φ₂ : FramedLink I' M').union (L₁.map φ₁) : FramedLink I' M') : Set M') =
        φ₁ '' (L₁ : Set M) ∪ φ₂ '' (L₂ : Set M₂) := fun L₁ L₂ => by
    rw [FramedLink.coe_map_union h₂ hinj₂ ho₂ L₂ (hd₁ L₁), FramedLink.coe_map h₁ hinj₁ ho₁ L₁,
      Set.union_comm]
  -- the bands of `φ₂(L₂)` are outside the range of `φ₁`
  have hbands : ∀ L₂ : FramedLink I₂ M₂, ∃ (m : ℕ) (c : Fin m → ℝ × ℝ → M'), IsBandFamily I' c ∧
      Disjoint (range φ₁) (bandSet c) ∧ φ₂ '' (L₂ : Set M₂) = bandSet c := fun L₂ => by
    obtain ⟨m, c, hc, hLc⟩ := (L₂.map φ₂ : FramedLink I' M').exists_bands
    have hLc : ((L₂.map φ₂ : FramedLink I' M') : Set M') = bandSet c := hLc
    rw [FramedLink.coe_map h₂ hinj₂ ho₂ L₂] at hLc
    exact ⟨m, c, hc, hLc ▸ hdisj.mono_right (image_subset_range _ _), hLc⟩
  refine ⟨lift o R A (fun L₁ => unionRight o₂ o' R A φ₂ (L₁.map φ₁)) ?_ ?_ ?_, ?_⟩
  · intro L₁ L₁' h
    refine hom_ext o₂ R A fun L₂ => ?_
    rw [unionRight_mk h₂ hinj₂ ho₂ (hd₁ L₁), unionRight_mk h₂ hinj₂ ho₂ (hd₁ L₁')]
    obtain ⟨m, c, hc, hcd, hce⟩ := hbands L₂
    exact mk_eq_of_isotopic o' R A (FramedLink.IsotopicB.of_image_union h₁ hinj₁ ho₁ hc hcd h _ _
      (by rw [hval, hce]) (by rw [hval, hce]))
  · intro Lp L0 Li h
    refine hom_ext o₂ R A fun L₂ => ?_
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      unionRight_mk h₂ hinj₂ ho₂ (hd₁ Lp), unionRight_mk h₂ hinj₂ ho₂ (hd₁ L0),
      unionRight_mk h₂ hinj₂ ho₂ (hd₁ Li)]
    obtain ⟨m, c, hc, hcd, hce⟩ := hbands L₂
    exact mk_skeinTriple o' R A (h.of_image_union h₁ hinj₁ ho₁ hc hcd
      (by rw [hval, hce]) (by rw [hval, hce]) (by rw [hval, hce]))
  · intro L₁ L₁' h
    refine hom_ext o₂ R A fun L₂ => ?_
    rw [LinearMap.neg_apply, LinearMap.smul_apply,
      unionRight_mk h₂ hinj₂ ho₂ (hd₁ L₁), unionRight_mk h₂ hinj₂ ho₂ (hd₁ L₁')]
    obtain ⟨m, c, hc, hcd, hce⟩ := hbands L₂
    exact mk_trivialUnion o' R A (h.of_image_union h₁ hinj₁ ho₁ (hce ▸ hcd)
      (by rw [hval]) (by rw [hval]))
  · intro L₁ L₂ L hL
    rw [lift_mk, unionRight_mk h₂ hinj₂ ho₂ (hd₁ L₁)]
    exact congrArg (mk o' R A) (FramedLink.ext ((hval L₁ L₂).trans hL.symm))

end Pairing

end SkeinModule

end Skein
