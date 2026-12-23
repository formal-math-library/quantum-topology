/-
Families of maps of singular manifolds as maps of products with vector spaces.
-/
import Canon.Lemmas.Topology.Conical.EmbeddingImage

/-!
# Families as maps of products

A family of conically smooth open embeddings from `X` to `Y` over a vector space `E` is defined in
the charts of `X` and `Y`.  It is a conically smooth open embedding `E × X → E × Y` over `E`.

## Main definitions

* `Topology.IsVectorProduct E X P e`: `P` is the product `E × X`.

## Main results

* `Topology.IsVectorProduct.isOpenEmbeddingFamily_prod_iff`: families over `E' × E` are families
  over `E'` of maps of the products with `E`.
* `Topology.IsVectorProduct.isConicallySmoothOpenEmbedding_prod_iff`,
  `Topology.IsVectorProduct.isOpenEmbeddingFamily_iff_isConicallySmoothOpenEmbedding`: families over
  `E` are open embeddings of the products.
-/

open Set

noncomputable section

namespace Topology

variable {X Y P Q : ConicallySmoothStratifiedSpace} {E E' : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- It suffices to test a family in one pair of charts around each point. -/
theorem isConicallySmoothFamilyOn_of_cover {S : Set (E × X.carrier)} {f : E × X.carrier → Y.carrier}
    (h : ∀ z ∈ S, ∃ φ ∈ X.charts, ∃ ψ ∈ Y.charts, ∃ O : Set (E × X.carrier), IsOpen O ∧ z ∈ O ∧
      z.2 ∈ range φ.map ∧ ∃ g : (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier →
          EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier,
        EqOn (ψ.map ∘ g) (f ∘ φ.prodMap E) (φ.prodMap E ⁻¹' (S ∩ O)) ∧
          conicallySmoothLevel.SmoothOn φ.str ψ.str (E × EuclideanSpace ℝ (Fin φ.dim))
            (EuclideanSpace ℝ (Fin ψ.dim)) (φ.prodMap E ⁻¹' (S ∩ O)) g) :
    IsConicallySmoothFamilyOn E S f := by
  intro φ' hφ' ψ' hψ' g' hg'
  refine ConicalLevel.SmoothOn.of_local fun y hy => ?_
  obtain ⟨φ, hφ, ψ, hψ, O, hO, hyO, hyφ, g, hg, hgs⟩ := h _ hy.1
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin ψ'.dim) × OpenCone ψ'.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  let t := Function.invFun φ.map ∘ φ'.map
  have h₁ := (smoothOn_transition X.str hφ' hφ t (φ'.map ⁻¹' range φ.map)
    fun z hz => Function.invFun_eq hz).lift
      (ContinuousLinearEquiv.refl ℝ (E × EuclideanSpace ℝ (Fin φ'.dim)))
      (ContinuousLinearEquiv.refl ℝ (E × EuclideanSpace ℝ (Fin φ.dim)))
  have h₂ := smoothOn_transition Y.str hψ hψ' (Function.invFun ψ'.map ∘ ψ.map)
    (ψ.map ⁻¹' range ψ'.map) fun z hz => Function.invFun_eq hz
  let T : (E × EuclideanSpace ℝ (Fin φ'.dim)) × OpenCone φ'.link.carrier →
      (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier :=
    fun w => ((w.1.1, (t (w.1.2, w.2)).1), (t (w.1.2, w.2)).2)
  have hT : ∀ w ∈ φ'.prodMap E ⁻¹' (O ∩ {z | z.2 ∈ range φ.map}),
      φ.prodMap E (T w) = φ'.prodMap E w := fun w hw =>
    Prod.ext rfl (Function.invFun_eq hw.2)
  refine ⟨φ'.prodMap E ⁻¹' (O ∩ {z | z.2 ∈ range φ.map}), (hO.inter
    ((X.str.isOpenEmbedding_map hφ).isOpen_range.preimage continuous_snd)).preimage
      (continuous_prodMap hφ'), ⟨hyO, hyφ⟩, ?_⟩
  have hTs : conicallySmoothLevel.SmoothOn φ'.str φ.str (E × EuclideanSpace ℝ (Fin φ'.dim))
      (E × EuclideanSpace ℝ (Fin φ.dim)) (φ'.prodMap E ⁻¹' (S ∩ f ⁻¹' range ψ'.map) ∩
        φ'.prodMap E ⁻¹' (O ∩ {z | z.2 ∈ range φ.map})) T :=
    (h₁.mono fun w hw => hw.2.2).congr fun _ _ => rfl
  have hgT : ∀ w ∈ φ'.prodMap E ⁻¹' (S ∩ f ⁻¹' range ψ'.map) ∩
        φ'.prodMap E ⁻¹' (O ∩ {z | z.2 ∈ range φ.map}),
      T w ∈ φ.prodMap E ⁻¹' (S ∩ O) ∧ ψ.map (g (T w)) = f (φ'.prodMap E w) := fun w hw => by
    have hm : T w ∈ φ.prodMap E ⁻¹' (S ∩ O) := by
      rw [mem_preimage, hT w hw.2]
      exact ⟨hw.1.1, hw.2.1⟩
    exact ⟨hm, (hg hm).trans (congrArg f (hT w hw.2))⟩
  refine (h₂.comp (hgs.comp hTs fun w hw => (hgT w hw).1) fun w hw => ?_).congr fun w hw =>
    (Y.str.isOpenEmbedding_map hψ').injective ((hg' hw.1).trans ?_)
  · show ψ.map (g (T w)) ∈ range ψ'.map
    rw [(hgT w hw).2]
    exact hw.1.2
  · refine ((hgT w hw).2.symm.trans (Function.invFun_eq ?_).symm)
    rw [(hgT w hw).2]
    exact hw.1.2

/-- The space `P` is, through `e`, the product of `X` with the normed space `E`: its points lie in
the strata of their second coordinates, and the products of `E` with the charts of `X` are charts.
-/
structure IsVectorProduct (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X P : ConicallySmoothStratifiedSpace) (e : P.carrier ≃ₜ E × X.carrier) : Prop where
  /-- The strata of `P` are ordered as those of `X`. -/
  strat_le_iff : ∀ w w', P.toStratifiedSpace.strat w ≤ P.toStratifiedSpace.strat w' ↔
    X.toStratifiedSpace.strat (e w).2 ≤ X.toStratifiedSpace.strat (e w').2
  /-- Products of charts are charts. -/
  exists_chart : ∀ φ ∈ X.charts, ∃ (n : ℕ)
    (ι : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E × EuclideanSpace ℝ (Fin φ.dim)),
      (⟨n, φ.link, φ.str, fun z => e.symm (φ.prodMap E (ι z.1, z.2))⟩ :
        BasicChart ConicallySmoothStructure P.toStratifiedSpace) ∈ P.charts

namespace IsVectorProduct

variable (E') in
omit [NormedSpace ℝ E] [NormedSpace ℝ E'] in
/-- The coordinates of the product of `P` with a further normed space. -/
def coordinates (e : P.carrier ≃ₜ E × X.carrier) : E' × P.carrier ≃ₜ (E' × E) × X.carrier :=
  ((Homeomorph.refl E').prodCongr e).trans (Homeomorph.prodAssoc E' E X.carrier).symm

/-- A family of maps from `X` to `Y` over `E' × E`, as a family of maps from `P` to `Q`. -/
def read (e : P.carrier ≃ₜ E × X.carrier) (e' : Q.carrier ≃ₜ E × Y.carrier)
    (f : (E' × E) × X.carrier → Y.carrier) (w : E' × P.carrier) : Q.carrier :=
  e'.symm ((e w.2).1, f (coordinates E' e w))

variable {e : P.carrier ≃ₜ E × X.carrier} {e' : Q.carrier ≃ₜ E × Y.carrier}

/-- The smooth families of maps over `E' × E` are those of maps of the products over `E'`. -/
theorem isConicallySmoothFamilyOn_iff (hP : IsVectorProduct E X P e) (hQ : IsVectorProduct E Y Q e')
    {S : Set ((E' × E) × X.carrier)} {f : (E' × E) × X.carrier → Y.carrier}
    (hf : ContinuousOn f S) : IsConicallySmoothFamilyOn (E' × E) S f ↔
      IsConicallySmoothFamilyOn E' (coordinates E' e ⁻¹' S) (read e e' f) := by
  constructor
  · intro h
    refine isConicallySmoothFamilyOn_of_cover fun w hw => ?_
    obtain ⟨φ, hφ, ⟨p, c⟩, hpc⟩ := X.str.exists_mem_range_map (e w.2).2
    obtain ⟨ψ, hψ, hwψ⟩ := Y.str.exists_mem_range_map (f (coordinates E' e w))
    obtain ⟨n, ι, hΦ⟩ := hP.exists_chart φ hφ
    obtain ⟨m, κ, hΨ⟩ := hQ.exists_chart ψ hψ
    obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hf _ (Y.str.isOpenEmbedding_map hψ).isOpen_range
    have := X.str.compactSpace_link hφ
    have := Y.str.compactSpace_link hψ
    have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    let g := Function.invFun ψ.map ∘ f ∘ φ.prodMap (E' × E)
    let A : (E' × EuclideanSpace ℝ (Fin n)) × OpenCone φ.link.carrier →
        ((E' × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier :=
      fun w => (((w.1.1, (ι w.1.2).1), (ι w.1.2).2), w.2)
    have hA : ∀ z : (E' × EuclideanSpace ℝ (Fin n)) × OpenCone φ.link.carrier,
        coordinates E' e (z.1.1, e.symm (φ.prodMap E (ι z.1.2, z.2))) = φ.prodMap (E' × E) (A z) :=
      fun z => by
        show ((z.1.1, (e (e.symm _)).1), (e (e.symm _)).2) = _
        rw [e.apply_symm_apply]
        rfl
    have hg : ∀ z, φ.prodMap (E' × E) (A z) ∈ S ∩ O →
        ψ.map (g (A z)) = f (φ.prodMap (E' × E) (A z)) := fun z hz =>
      Function.invFun_eq (hOeq.symm.subset ⟨hz.2, hz.1⟩).1
    have hm : ∀ z, coordinates E' e (z.1.1, e.symm (φ.prodMap E (ι z.1.2, z.2))) ∈ S ∩ O →
        φ.prodMap (E' × E) (A z) ∈ S ∩ O := fun z hz => hA z ▸ hz
    refine ⟨_, hΦ, _, hΨ, coordinates E' e ⁻¹' O, hO.preimage (coordinates E' e).continuous,
      (hOeq.subset ⟨hwψ, hw⟩).1, ⟨(ι.symm ((e w.2).1, p), c), ?_⟩,
      fun z => (κ.symm ((ι z.1.2).1, (g (A z)).1), (g (A z)).2), fun z hz => ?_, ?_⟩
    · show e.symm (φ.prodMap E (ι (ι.symm _), c)) = w.2
      rw [ι.apply_symm_apply]
      exact e.symm_apply_eq.2 (Prod.ext rfl hpc)
    · show e'.symm (ψ.prodMap E (κ (κ.symm _), _)) =
        e'.symm ((e (e.symm _)).1, f (coordinates E' e _))
      rw [κ.apply_symm_apply, e.apply_symm_apply]
      exact congrArg e'.symm (Prod.ext rfl ((hg z (hm z hz)).trans (congrArg f (hA z).symm)))
    · have hAs := Conical.smoothOn_base φ.str (U := BasicChart.prodMap E' (X := P.toStratifiedSpace)
          ⟨n, φ.link, φ.str, fun z => e.symm (φ.prodMap E (ι z.1, z.2))⟩ ⁻¹'
            (coordinates E' e ⁻¹' S ∩ coordinates E' e ⁻¹' O))
        (u := fun p : E' × EuclideanSpace ℝ (Fin n) => ((p.1, (ι p.2).1), (ι p.2).2)) isOpen_univ
        (by fun_prop) (mapsTo_univ _ _)
      have hgs := (h φ hφ ψ hψ g fun y hy => Function.invFun_eq hy.2).comp hAs fun z hz =>
        ⟨(hm z hz).1, (hOeq.symm.subset ⟨(hm z hz).2, (hm z hz).1⟩).1⟩
      exact (Conical.smoothOn_base ψ.str (u := κ.symm) isOpen_univ κ.symm.contDiff.contDiffOn
        (mapsTo_univ _ _)).comp (hgs.pair ((ContinuousLinearMap.fst ℝ E _).comp
          ((ι : EuclideanSpace ℝ (Fin n) →L[ℝ] E × EuclideanSpace ℝ (Fin φ.dim)).comp
            (ContinuousLinearMap.snd ℝ E' _)))) (mapsTo_univ _ _)
  · intro h
    refine isConicallySmoothFamilyOn_of_cover fun z hz => ?_
    obtain ⟨φ, hφ, hzφ⟩ := X.str.exists_mem_range_map z.2
    obtain ⟨ψ, hψ, hzψ⟩ := Y.str.exists_mem_range_map (f z)
    obtain ⟨n, ι, hΦ⟩ := hP.exists_chart φ hφ
    obtain ⟨m, κ, hΨ⟩ := hQ.exists_chart ψ hψ
    obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hf _ (Y.str.isOpenEmbedding_map hψ).isOpen_range
    have := X.str.compactSpace_link hφ
    have := Y.str.compactSpace_link hψ
    have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    let B : ((E' × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier →
        (E' × EuclideanSpace ℝ (Fin n)) × OpenCone φ.link.carrier :=
      fun z => ((z.1.1.1, ι.symm (z.1.1.2, z.1.2)), z.2)
    let g : ((E' × E) × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier →
        EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier :=
      Function.invFun ψ.map ∘ f ∘ φ.prodMap (E' × E)
    let G : (E' × EuclideanSpace ℝ (Fin n)) × OpenCone φ.link.carrier →
        EuclideanSpace ℝ (Fin m) × OpenCone ψ.link.carrier :=
      fun w => (κ.symm ((ι w.1.2).1, (g (((w.1.1, (ι w.1.2).1), (ι w.1.2).2), w.2)).1),
        (g (((w.1.1, (ι w.1.2).1), (ι w.1.2).2), w.2)).2)
    have hA : ∀ w : (E' × EuclideanSpace ℝ (Fin n)) × OpenCone φ.link.carrier,
        coordinates E' e (w.1.1, e.symm (φ.prodMap E (ι w.1.2, w.2))) =
          φ.prodMap (E' × E) (((w.1.1, (ι w.1.2).1), (ι w.1.2).2), w.2) := fun w => by
      show ((w.1.1, (e (e.symm _)).1), (e (e.symm _)).2) = _
      rw [e.apply_symm_apply]
      rfl
    have hG := h _ hΦ _ hΨ G fun w hw => by
      obtain ⟨y, hy⟩ := hw.2
      show e'.symm (ψ.prodMap E (κ (κ.symm _), _)) =
        e'.symm ((e (e.symm _)).1, f (coordinates E' e _))
      rw [κ.apply_symm_apply, e.apply_symm_apply]
      refine congrArg e'.symm (Prod.ext rfl
        ((Function.invFun_eq ?_).trans (congrArg f (hA w).symm)))
      exact ⟨_, (congrArg Prod.snd (e'.symm.injective hy)).trans (congrArg f (hA w))⟩
    have hB : ∀ w, coordinates E' e ((B w).1.1, e.symm (φ.prodMap E (ι (B w).1.2, (B w).2))) =
        φ.prodMap (E' × E) w := fun w => by
      rw [hA]
      simp [B]
    refine ⟨φ, hφ, ψ, hψ, O, hO, (hOeq.subset ⟨hzψ, hz⟩).1, hzφ, g, fun w hw =>
      Function.invFun_eq (hOeq.symm.subset ⟨hw.2, hw.1⟩).1, ?_⟩
    have hBs := Conical.smoothOn_base φ.str (U := φ.prodMap (E' × E) ⁻¹' (S ∩ O))
      (u := fun p : (E' × E) × EuclideanSpace ℝ (Fin φ.dim) => (p.1.1, ι.symm (p.1.2, p.2)))
      isOpen_univ (by fun_prop) (mapsTo_univ _ _)
    refine ((Conical.smoothOn_base ψ.str (u := fun q => (κ q).2) isOpen_univ
      (by fun_prop) (mapsTo_univ _ _)).comp (hG.comp hBs fun w hw => ?_)
        (mapsTo_univ _ _)).congr fun w hw => ?_
    · obtain ⟨y, hy⟩ := (hOeq.symm.subset ⟨hw.2, hw.1⟩).1
      refine ⟨(congrArg (· ∈ S) (hB w)).mpr hw.1, (κ.symm ((ι (B w).1.2).1, y.1), y.2), ?_⟩
      show e'.symm (ψ.prodMap E (κ (κ.symm _), _)) =
        e'.symm ((e (e.symm _)).1, f (coordinates E' e _))
      rw [κ.apply_symm_apply, e.apply_symm_apply]
      exact congrArg e'.symm (Prod.ext rfl (hy.trans (congrArg f (hB w).symm)))
    · have hw' : ((((B w).1.1, (ι (B w).1.2).1), (ι (B w).1.2).2), (B w).2) = w := by simp [B]
      show g w = ((κ (κ.symm (_, (g _).1))).2, (g _).2)
      rw [κ.apply_symm_apply, hw']

omit [NormedSpace ℝ E] [NormedSpace ℝ E'] in
/-- The graph of a family in the coordinates of the products. -/
theorem coordinates_graph (f : (E' × E) × X.carrier → Y.carrier) (w : E' × P.carrier) :
    coordinates E' e' (w.1, read e e' f w) =
      ((coordinates E' e w).1, f (coordinates E' e w)) := by
  show ((w.1, (e' (e'.symm _)).1), (e' (e'.symm _)).2) = _
  rw [e'.apply_symm_apply]
  rfl

/-- **The families of open embeddings over `E' × E` are those of the products over `E'`.** -/
theorem isOpenEmbeddingFamily_prod_iff (hP : IsVectorProduct E X P e)
    (hQ : IsVectorProduct E Y Q e') {f : (E' × E) × X.carrier → Y.carrier} :
    IsOpenEmbeddingFamily (E' × E) f ↔ IsOpenEmbeddingFamily E' (read e e' f) := by
  let hX := coordinates E' e
  let hY := coordinates E' e'
  have hgraph : (fun w : E' × P.carrier => (w.1, read e e' f w)) =
      hY.symm ∘ (fun z => (z.1, f z)) ∘ hX :=
    funext fun w => hY.injective ((coordinates_graph f w).trans (hY.apply_symm_apply _).symm)
  have hopen : IsOpenEmbedding (fun z => (z.1, f z)) ↔
      IsOpenEmbedding fun w : E' × P.carrier => (w.1, read e e' f w) := by
    rw [hgraph]
    refine ⟨fun hf => hY.symm.isOpenEmbedding.comp (hf.comp hX.isOpenEmbedding), fun hf => ?_⟩
    have := hY.isOpenEmbedding.comp (hf.comp hX.symm.isOpenEmbedding)
    convert this using 1
    funext z
    simp
  rw [Supplements.isOpenEmbeddingFamily_iff, Supplements.isOpenEmbeddingFamily_iff, ← hopen]
  refine and_congr_right fun hf => and_congr ?_ (and_congr
    (isConicallySmoothFamilyOn_iff hP hQ (continuous_snd.comp hf.continuous).continuousOn) ?_)
  · have hcc : ∀ w w', hX w' ∈ connectedComponent (hX w) ↔ w' ∈ connectedComponent w := fun w w' =>
      ⟨fun h => by
        simpa using hX.symm.continuous.mapsTo_connectedComponent _ h,
        fun h => hX.continuous.mapsTo_connectedComponent _ h⟩
    have hQ' : ∀ w w', Q.toStratifiedSpace.strat (read e e' f w) ≤
        Q.toStratifiedSpace.strat (read e e' f w') ↔
          Y.toStratifiedSpace.strat (f (hX w)) ≤ Y.toStratifiedSpace.strat (f (hX w')) :=
      fun w w' => by
        rw [hQ.strat_le_iff]
        simp [read, hX]
    rw [hX.surjective.forall]
    refine forall_congr' fun w => ?_
    rw [hX.surjective.forall]
    refine forall_congr' fun w' => ?_
    rw [hcc, hQ', hP.strat_le_iff]
    rfl
  · have hrange : (range fun w : E' × P.carrier => (w.1, read e e' f w)) =
        hY ⁻¹' range fun z => (z.1, f z) := by
      rw [hgraph, range_comp, hX.surjective.range_comp, hY.symm.image_eq_preimage_symm]
      rfl
    rw [hrange]
    constructor
    · intro h K hK
      let k : (E' × E) × Y.carrier → X.carrier := fun y => (e (K (hY.symm y))).2
      have hk : ∀ z, k (z.1, f z) = z.2 := hX.surjective.forall.2 fun w => by
        show (e (K (hY.symm _))).2 = (e w.2).2
        rw [← coordinates_graph f w, hY.symm_apply_apply, hK]
      refine ((isConicallySmoothFamilyOn_iff hQ hP (continuousOn_inverse hf hk)).1 (h k hk)).congr
        fun v hv => ?_
      obtain ⟨w, rfl⟩ := hrange.symm.subset hv
      show K (w.1, read e e' f w) = e.symm ((e' (e'.symm _)).1, k (hY (w.1, read e e' f w)))
      rw [hK, e'.apply_symm_apply, coordinates_graph, hk]
      exact (e.symm_apply_apply w.2).symm
    · intro h k hk
      refine (isConicallySmoothFamilyOn_iff hQ hP (continuousOn_inverse hf hk)).2 (h _ fun w => ?_)
      show e.symm ((e' (e'.symm _)).1, k (hY (w.1, read e e' f w))) = w.2
      rw [e'.apply_symm_apply, coordinates_graph, hk]
      exact e.symm_apply_apply w.2

/-- **Families are open embeddings of the products.**  A map of the products over `E` is a conically
smooth open embedding exactly when it is a family of open embeddings over `E` and lies over one map
of the posets of strata which reflects the order between the strata that are met. -/
theorem isConicallySmoothOpenEmbedding_prod_iff (hP : IsVectorProduct E X P e)
    (hQ : IsVectorProduct E Y Q e') {f : E × X.carrier → Y.carrier} {F : P.carrier → Q.carrier}
    (hF : ∀ w, e' (F w) = ((e w).1, f (e w))) :
    IsConicallySmoothOpenEmbedding F ↔ IsOpenEmbeddingFamily E f ∧
      (∃ G : StratifiedHom P.toStratifiedSpace.strat Q.toStratifiedSpace.strat,
        ⇑G.toContinuousMap = F) ∧
      ∀ w w', Q.toStratifiedSpace.strat (F w) ≤ Q.toStratifiedSpace.strat (F w') →
        P.toStratifiedSpace.strat w ≤ P.toStratifiedSpace.strat w' := by
  have hread : read (E' := Fin 0 → ℝ) e e' (fun z => f (z.1.2, z.2)) = fun w => F w.2 :=
    funext fun w => e'.symm_apply_eq.2 (hF w.2).symm
  constructor
  · intro h
    refine ⟨?_, h.1.1.1, h.1.2.2.1⟩
    have h' := h.isOpenEmbeddingFamily (Fin 0 → ℝ)
    rw [← hread, ← isOpenEmbeddingFamily_prod_iff hP hQ] at h'
    exact h'.pullback (A := fun t => (0, t)) (contDiff_const.prodMk contDiff_id)
  · rintro ⟨h, ⟨G, hG⟩, hle⟩
    have h' := h.pullback (E' := (Fin 0 → ℝ) × E) (A := Prod.snd) contDiff_snd
    rw [isOpenEmbeddingFamily_prod_iff hP hQ, hread] at h'
    exact h'.isConicallySmoothOpenEmbedding G (fun w => congrFun hG w) hle

/-- **Families are open embeddings of the products**, if `X` is connected and all strata of `P`,
finite in number, are met. -/
theorem isOpenEmbeddingFamily_iff_isConicallySmoothOpenEmbedding (hP : IsVectorProduct E X P e)
    (hQ : IsVectorProduct E Y Q e') [PreconnectedSpace X.carrier]
    [Finite P.toStratifiedSpace.poset] (hs : Function.Surjective P.toStratifiedSpace.strat)
    {f : E × X.carrier → Y.carrier} {F : P.carrier → Q.carrier}
    (hF : ∀ w, e' (F w) = ((e w).1, f (e w))) :
    IsOpenEmbeddingFamily E f ↔ IsConicallySmoothOpenEmbedding F := by
  rw [isConicallySmoothOpenEmbedding_prod_iff hP hQ hF]
  refine ⟨fun h => ?_, And.left⟩
  have hle : ∀ w w', Q.toStratifiedSpace.strat (F w) ≤ Q.toStratifiedSpace.strat (F w') ↔
      P.toStratifiedSpace.strat w ≤ P.toStratifiedSpace.strat w' := fun w w' => by
    rw [hQ.strat_le_iff, hP.strat_le_iff, hF, hF]
    refine (Supplements.isOpenEmbeddingFamily_iff.1 h).2.1 _ _ ?_
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  have hFc : Continuous F := by
    have := e'.symm.continuous.comp (h.1.continuous.comp e.continuous)
    exact this.congr fun w => e'.symm_apply_eq.2 (hF w).symm
  choose w hw using hs
  refine ⟨h, ⟨⟨⟨F, hFc⟩, ⟨fun q => Q.toStratifiedSpace.strat (F (w q)),
    continuous_of_monotone_of_finite fun q q' hq => (hle _ _).2 ?_⟩, fun x => ?_⟩, rfl⟩,
      fun w w' => (hle w w').1⟩
  · rw [hw, hw]
    exact hq
  · have hx := hw (P.toStratifiedSpace.strat x)
    exact le_antisymm ((hle _ _).2 hx.ge) ((hle _ _).2 hx.le)

end IsVectorProduct

end Topology
