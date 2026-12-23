/-
Bands, isotopies of bands, oriented balls and skein triples under embeddings.
-/
import Canon.Skein.Module
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.StackRelations
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Framed links and skein relations under embeddings

Let `j : M → M'` be a smooth injective map between oriented manifolds which preserves
orientation, for instance an orientation-preserving diffeomorphism or the inclusion of an open
piece.  This file shows that `j` carries the ingredients of the skein module of `M` to those of
`M'`, also in the presence of a fixed family of bands `c` of `M'` whose bands are disjoint from
the range of `j`:

* `Skein.IsBandFamily.comp_of_preserves`, `Skein.IsBandFamily.comp_append`: families of bands
  go to families of bands, also when put side by side with `c`;
* `Skein.FramedLink.BandIsotopic.of_image_union`, `Skein.FramedLink.IsotopicB.of_image_union`: an
  isotopy from `L` to `L₁` gives an isotopy from `j '' L ∪ bandSet c` to `j '' L₁ ∪ bandSet c`;
* `Skein.FramedLink.bandIsotopic_of_family_union`: a smooth family of embeddings `G u` gives an
  isotopy of bands from `G 0 '' L ∪ bandSet c` to `G 1 '' L ∪ bandSet c`;
* `Skein.IsOrientedBall.comp`: oriented coordinate balls go to oriented coordinate balls;
* `Skein.IsSkeinTriple.of_image_union`, `Skein.IsTrivialUnion.of_image_union`: skein triples and
  unions with a trivial framed knot are preserved.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-! ### Families of bands -/

omit [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] in
/-- For an injective map `j` and a set `U` disjoint from its range, the part of `j '' S ∪ U`
inside `j '' V` is the image of the part of `S` inside `V`. -/
theorem image_union_inter_image {j : M → M'} (hinj : Injective j) {U : Set M'}
    (hU : Disjoint (range j) U) (S V : Set M) : (j '' S ∪ U) ∩ j '' V = j '' (S ∩ V) := by
  have h : U ∩ j '' V = ∅ :=
    (hU.symm.mono_right (image_subset_range j V)).inter_eq
  rw [union_inter_distrib_right, ← image_inter hinj, h, union_empty]

omit [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] in
/-- For an injective map `j` and a set `U` disjoint from its range, the part of `j '' S ∪ U`
outside `j '' V` is `U` together with the image of the part of `S` outside `V`. -/
theorem image_union_diff_image {j : M → M'} (hinj : Injective j) {U : Set M'}
    (hU : Disjoint (range j) U) (S V : Set M) : (j '' S ∪ U) \ j '' V = j '' (S \ V) ∪ U := by
  have h : U \ j '' V = U :=
    (hU.symm.mono_right (image_subset_range j V)).sdiff_eq_left
  rw [union_sdiff_distrib, ← image_sdiff hinj, h]

variable [IsManifold I ∞ M] [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- The differentials of an orientation-preserving map are injective. -/
theorem injective_mfderiv_of_preserves {j : M → M'} (ho : o.Preserves o' j) (x : M) :
    Injective (mfderiv I I' j x) := by
  obtain ⟨B, hB, -⟩ := ho x
  intro v w hvw
  exact B.injective ((hB v).trans (hvw.trans (hB w).symm))

/-- The differentials of an orientation-preserving map are surjective. -/
theorem surjective_mfderiv_of_preserves {j : M → M'} (ho : o.Preserves o' j) (x : M) :
    Surjective (mfderiv I I' j x) := by
  obtain ⟨B, hB, -⟩ := ho x
  intro w
  obtain ⟨v, hv⟩ := B.surjective w
  exact ⟨v, (hB v).symm.trans hv⟩

/-- A smooth orientation-preserving map sends interior points to interior points. -/
theorem isInteriorPoint_of_preserves {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (ho : o.Preserves o' j) {x : M} (hx : I.IsInteriorPoint x) : I'.IsInteriorPoint (j x) :=
  (hj.mdifferentiable (by simp) x).isInteriorPoint_of_surjective_mfderiv
    (surjective_mfderiv_of_preserves ho x) hx

/-- A smooth injective orientation-preserving map carries a family of bands to a family of
bands. -/
theorem IsBandFamily.comp_of_preserves {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j) :
    IsBandFamily I' (fun i p => j (b i p)) :=
  hb.comp_of_injOn hj hinj.injOn (fun x _ => injective_mfderiv_of_preserves ho x)
    fun x hx => isInteriorPoint_of_preserves hj ho
      (by
        obtain ⟨i, s, t, ht, rfl⟩ := hx
        exact hb.2.2.2.2 i s t ht)

/-- A smooth injective orientation-preserving map `j` carries a family of bands `b` to a family
of bands which, put side by side with a family of bands `c` disjoint from the range of `j`,
forms one family of bands; it sweeps out `j '' bandSet b ∪ bandSet c`. -/
theorem IsBandFamily.comp_append {n m : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    {c : Fin m → ℝ × ℝ → M'} (hc : IsBandFamily I' c) (hdisj : Disjoint (range j) (bandSet c)) :
    IsBandFamily I' (Fin.append (fun i p => j (b i p)) c) ∧
      bandSet (Fin.append (fun i p => j (b i p)) c) = j '' bandSet b ∪ bandSet c := by
  refine ⟨(hb.comp_of_preserves hj hinj ho).append hc ?_, ?_⟩
  · rw [bandSet_comp j b]
    exact hdisj.mono_left (image_subset_range _ _)
  · rw [bandSet_append, bandSet_comp j b]

/-! ### Isotopies of bands -/

/-- Let `j : M → M'` be a smooth injective orientation-preserving map and `c` a family of bands
of `M'` disjoint from the range of `j`.  If an isotopy of bands joins the framed links `L` and
`L₁` of `M`, then an isotopy of bands joins any two framed links of `M'` whose underlying sets
are `j '' L ∪ bandSet c` and `j '' L₁ ∪ bandSet c`: move the bands of `L` by the isotopy composed
with `j` and keep the bands `c` fixed. -/
theorem FramedLink.BandIsotopic.of_image_union {L L₁ : FramedLink I M} (h : L.BandIsotopic L₁)
    {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    {m : ℕ} {c : Fin m → ℝ × ℝ → M'} (hc : IsBandFamily I' c)
    (hdisj : Disjoint (range j) (bandSet c)) {K K₁ : FramedLink I' M'}
    (hK : (K : Set M') = j '' (L : Set M) ∪ bandSet c)
    (hK₁ : (K₁ : Set M') = j '' (L₁ : Set M) ∪ bandSet c) : K.BandIsotopic K₁ := by
  obtain ⟨n, F, hF, hband, e0, e1⟩ := h
  refine ⟨n + m, fun u => Fin.append (fun i p => j (F u i p)) c, fun i => ?_, fun u hu => ?_, ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      have h1 : (fun p : ℝ × ℝ × ℝ => Fin.append (fun i q => j (F p.1 i q)) c (Fin.castAdd m i) p.2) =
          j ∘ fun p : ℝ × ℝ × ℝ => F p.1 i p.2 := by
        funext p
        rw [Fin.append_left]
        rfl
      rw [h1]
      exact hj.comp (hF i)
    | right i =>
      have h1 : (fun p : ℝ × ℝ × ℝ => Fin.append (fun i q => j (F p.1 i q)) c (Fin.natAdd n i) p.2) =
          c i ∘ fun p : ℝ × ℝ × ℝ => p.2 := by
        funext p
        rw [Fin.append_right]
        rfl
      rw [h1]
      exact (hc.1 i).comp contDiff_snd.contMDiff
  · exact ((hband u hu).comp_append hj hinj ho hc hdisj).1
  · rw [hK, e0, ((hband 0 ⟨le_rfl, zero_le_one⟩).comp_append hj hinj ho hc hdisj).2]
  · rw [hK₁, e1, ((hband 1 ⟨zero_le_one, le_rfl⟩).comp_append hj hinj ho hc hdisj).2]

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
/-- A smooth family of maps composed with a smooth family of bands is a smooth family of bands:
if `(u, x) ↦ G u x` is smooth on `ℝ × M` and `(u, p) ↦ F u i p` is smooth on `ℝ × (ℝ × ℝ)`, then
`(u, p) ↦ G u (F u i p)` is smooth. -/
theorem contMDiff_bands_comp {G : ℝ → M → M'}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ fun p : ℝ × M => G p.1 p.2) {F : ℝ → ℝ × ℝ → M}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 p.2) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I' ∞ fun p : ℝ × ℝ × ℝ => G p.1 (F p.1 p.2) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ × ℝ => p.1 :=
    contDiff_fst.contMDiff
  exact hG.comp (h1.prodMk hF)

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
/-- Two smooth families of bands put side by side form a smooth family of bands. -/
theorem contMDiff_bands_append {n m : ℕ} {F : ℝ → Fin n → ℝ × ℝ → M}
    {F' : ℝ → Fin m → ℝ × ℝ → M}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hF' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F' p.1 i p.2)
    (i : Fin (n + m)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Fin.append (F p.1) (F' p.1) i p.2 := by
  induction i using Fin.addCases with
  | left i =>
    have h1 : (fun p : ℝ × ℝ × ℝ => Fin.append (F p.1) (F' p.1) (Fin.castAdd m i) p.2) =
        fun p : ℝ × ℝ × ℝ => F p.1 i p.2 := by
      funext p
      rw [Fin.append_left]
    rw [h1]
    exact hF i
  | right i =>
    have h1 : (fun p : ℝ × ℝ × ℝ => Fin.append (F p.1) (F' p.1) (Fin.natAdd n i) p.2) =
        fun p : ℝ × ℝ × ℝ => F' p.1 i p.2 := by
      funext p
      rw [Fin.append_right]
    rw [h1]
    exact hF' i

omit [IsManifold I ∞ M] in
/-- A family of bands which does not depend on the parameter is a smooth family. -/
theorem contMDiff_bands_const {n : ℕ} {c : Fin n → ℝ × ℝ → M} (hc : IsBandFamily I c)
    (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => c i p.2 :=
  (hc.1 i).comp contDiff_snd.contMDiff

/-- Let `G u : M → M'` be a family of maps such that `(u, x) ↦ G u x` is smooth and such that,
for every `u` in `[0, 1]`, the map `G u` is injective, preserves orientation and has its range
disjoint from the bands of a fixed family `c` of bands of `M'`.  Then for every framed link `L`
of `M`, an isotopy of bands joins any two framed links of `M'` whose underlying sets are
`G 0 '' L ∪ bandSet c` and `G 1 '' L ∪ bandSet c`. -/
theorem FramedLink.bandIsotopic_of_family_union {G : ℝ → M → M'}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ fun p : ℝ × M => G p.1 p.2)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, Injective (G u))
    (ho : ∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o' (G u))
    {m : ℕ} {c : Fin m → ℝ × ℝ → M'} (hc : IsBandFamily I' c)
    (hdisj : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint (range (G u)) (bandSet c))
    (L : FramedLink I M) {K K₁ : FramedLink I' M'}
    (hK : (K : Set M') = G 0 '' (L : Set M) ∪ bandSet c)
    (hK₁ : (K₁ : Set M') = G 1 '' (L : Set M) ∪ bandSet c) : K.BandIsotopic K₁ := by
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb : (L : Set M) = bandSet b := hLb
  have hGu : ∀ u, ContMDiff I I' ∞ (G u) := fun u =>
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨n + m, fun u => Fin.append (fun i p => G u (b i p)) c,
    contMDiff_bands_append (F := fun u i p => G u (b i p)) (F' := fun _ => c)
      (fun i => contMDiff_bands_comp hG (F := fun _ => b i) (contMDiff_bands_const hb i))
      (contMDiff_bands_const hc),
    fun u hu => (hb.comp_append (hGu u) (hinj u hu) (ho u hu) hc (hdisj u hu)).1, ?_, ?_⟩
  · rw [hK, hLb, (hb.comp_append (hGu 0) (hinj 0 h0) (ho 0 h0) hc (hdisj 0 h0)).2]
  · rw [hK₁, hLb, (hb.comp_append (hGu 1) (hinj 1 h1) (ho 1 h1) hc (hdisj 1 h1)).2]

/-! ### Isotopies of framed links -/

/-- For a smooth injective orientation-preserving map `j`, a framed link `L` of `M` and a family
of bands `c` of `M'` disjoint from the range of `j`, there is a framed link of `M'` with
underlying set `j '' L ∪ bandSet c`. -/
theorem FramedLink.exists_coe_eq_image_union (L : FramedLink I M) {j : M → M'}
    (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    {m : ℕ} {c : Fin m → ℝ × ℝ → M'} (hc : IsBandFamily I' c)
    (hdisj : Disjoint (range j) (bandSet c)) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M'), IsBandFamily I' b ∧
      j '' (L : Set M) ∪ bandSet c = bandSet b := by
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb : (L : Set M) = bandSet b := hLb
  exact ⟨n + m, Fin.append (fun i p => j (b i p)) c, (hb.comp_append hj hinj ho hc hdisj).1, by
    rw [hLb, (hb.comp_append hj hinj ho hc hdisj).2]⟩

/-- Let `j : M → M'` be a smooth injective orientation-preserving map and `c` a family of bands
of `M'` disjoint from the range of `j`.  Isotopic framed links `L`, `L₁` of `M` are sent to
isotopic framed links of `M'`: any two framed links of `M'` with underlying sets
`j '' L ∪ bandSet c` and `j '' L₁ ∪ bandSet c` are isotopic. -/
theorem FramedLink.IsotopicB.of_image_union {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j) (ho : o.Preserves o' j) {m : ℕ} {c : Fin m → ℝ × ℝ → M'}
    (hc : IsBandFamily I' c) (hdisj : Disjoint (range j) (bandSet c))
    {L L₁ : FramedLink I M} (h : L.IsotopicB L₁) :
    ∀ K K₁ : FramedLink I' M', (K : Set M') = j '' (L : Set M) ∪ bandSet c →
      (K₁ : Set M') = j '' (L₁ : Set M) ∪ bandSet c → K.IsotopicB K₁ := by
  induction h with
  | rel S T hST =>
    intro K K₁ hK hK₁
    exact Relation.EqvGen.rel _ _ (hST.of_image_union hj hinj ho hc hdisj hK hK₁)
  | refl S =>
    intro K K₁ hK hK₁
    have : K = K₁ := FramedLink.ext (hK.trans hK₁.symm)
    rw [this]
    exact Relation.EqvGen.refl _
  | symm S T _ ih =>
    intro K K₁ hK hK₁
    exact Relation.EqvGen.symm _ _ (ih K₁ K hK₁ hK)
  | trans S T V _ _ ih₁ ih₂ =>
    intro K K₁ hK hK₁
    haveI := K.t2Space
    obtain ⟨n, b, hb, hTb⟩ := T.exists_coe_eq_image_union hj hinj ho hc hdisj
    exact Relation.EqvGen.trans _ _ _ (ih₁ K ⟨_, n, b, hb, hTb⟩ hK rfl)
      (ih₂ ⟨_, n, b, hb, hTb⟩ K₁ rfl hK₁)

/-! ### Oriented balls and skein relations -/

/-- A smooth injective orientation-preserving map carries oriented coordinate balls to oriented
coordinate balls. -/
theorem IsOrientedBall.comp {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ)
    {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j) :
    IsOrientedBall o' (j ∘ φ) :=
  ⟨hj.comp hφ.1,
    fun p => (ho (φ p)).comp (hφ.2.1 p) (hj.mdifferentiable (by simp) _)
      (hφ.1.mdifferentiable (by simp) _),
    hinj.comp_injOn hφ.2.2⟩

/-- Let `j : M → M'` be a smooth injective orientation-preserving map and `c` a family of bands
of `M'` disjoint from the range of `j`.  If three framed links of `M` form a skein triple, then
three framed links of `M'` whose underlying sets are the images of the three links together with
`bandSet c` form a skein triple. -/
theorem IsSkeinTriple.of_image_union {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li)
    {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    {m : ℕ} {c : Fin m → ℝ × ℝ → M'} (hc : IsBandFamily I' c)
    (hdisj : Disjoint (range j) (bandSet c)) {Lp' L0' Li' : FramedLink I' M'}
    (hp : (Lp' : Set M') = j '' (Lp : Set M) ∪ bandSet c)
    (h0 : (L0' : Set M') = j '' (L0 : Set M) ∪ bandSet c)
    (hi : (Li' : Set M') = j '' (Li : Set M) ∪ bandSet c) : IsSkeinTriple o' Lp' L0' Li' := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLb, hover, hunder⟩, e1, e2, e3, e4, e5⟩ := h
  refine ⟨j ∘ φ, hφ.comp hj hinj ho,
    ⟨n + m, Fin.append (fun i p => j (b i p)) c, (hb.comp_append hj hinj ho hc hdisj).1, ?_,
      hover.comp_append j c, hunder.comp_append j c⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, hLb, (hb.comp_append hj hinj ho hc hdisj).2]
  · rw [hp, image_comp, image_comp, image_union_inter_image hinj hdisj, e1]
  · rw [h0, image_comp, image_comp, image_union_inter_image hinj hdisj, e2]
  · rw [hi, image_comp, image_comp, image_union_inter_image hinj hdisj, e3]
  · rw [hp, h0, image_comp, image_union_diff_image hinj hdisj, image_union_diff_image hinj hdisj,
      e4]
  · rw [hp, hi, image_comp, image_union_diff_image hinj hdisj, image_union_diff_image hinj hdisj,
      e5]

/-- Let `j : M → M'` be a smooth injective orientation-preserving map and `U` a subset of `M'`
disjoint from its range.  If the framed link `L₁` of `M` is the union of `L` and a trivial framed
knot, then the same holds for framed links of `M'` whose underlying sets are the images of `L`
and `L₁` together with `U`. -/
theorem IsTrivialUnion.of_image_union {L L₁ : FramedLink I M} (h : IsTrivialUnion o L L₁)
    {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    {U : Set M'} (hU : Disjoint (range j) U) {L' L₁' : FramedLink I' M'}
    (hL : (L' : Set M') = j '' (L : Set M) ∪ U) (hL₁ : (L₁' : Set M') = j '' (L₁ : Set M) ∪ U) :
    IsTrivialUnion o' L' L₁' := by
  obtain ⟨φ, hφ, hd, e⟩ := h
  refine ⟨j ∘ φ, hφ.comp hj hinj ho, ?_, ?_⟩
  · rw [hL, image_comp, disjoint_union_right]
    exact ⟨(disjoint_image_iff hinj).2 hd, hU.mono_left (image_subset_range _ _)⟩
  · rw [hL₁, hL, e, Set.image_union, image_comp, union_right_comm]

end Skein
