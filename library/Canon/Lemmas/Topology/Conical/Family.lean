/-
Composition and base change of families.
-/
import Canon.Topology.Stratified.Conical.Family
import Canon.Lemmas.Topology.Conical.Components

/-!
# Composition and base change of families of maps

Families of conically smooth open embeddings compose parameter by parameter, contain the
identity, and pull back along smooth maps of the parameters.

## Main results

* `Supplements.isOpenEmbeddingFamily_iff`: families of open embeddings by the order of the strata
  between points of one component.
* `Topology.IsOpenEmbeddingFamily.comp`, `Topology.isOpenEmbeddingFamily_id`,
  `Topology.IsOpenEmbeddingFamily.pullback`.
* `Topology.IsOpenEmbeddingFamily.isConicallySmoothOpenEmbedding`.
-/

open Set Filter

noncomputable section

namespace Supplements

open Topology

/-- **Families of open embeddings by the order of the strata.**  The clause on the posets of strata
amounts to keeping and reflecting the order of the strata between points of one component. -/
theorem isOpenEmbeddingFamily_iff {X Y : ConicallySmoothStratifiedSpace} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E × X.carrier → Y.carrier} :
    IsOpenEmbeddingFamily E f ↔ IsOpenEmbedding (fun z => (z.1, f z)) ∧
      (∀ w, ∀ w' ∈ connectedComponent w,
        (Y.toStratifiedSpace.strat (f w) ≤ Y.toStratifiedSpace.strat (f w') ↔
          X.toStratifiedSpace.strat w.2 ≤ X.toStratifiedSpace.strat w'.2)) ∧
      IsConicallySmoothFamilyOn E univ f ∧
      ∀ k : E × Y.carrier → X.carrier, (∀ z, k (z.1, f z) = z.2) →
        IsConicallySmoothFamilyOn E (range fun z => (z.1, f z)) k := by
  have hcc : ∀ w w' : E × X.carrier, w' ∈ connectedComponent w ↔ w'.2 ∈ connectedComponent w.2 :=
    fun w w' => by
      rw [← Prod.mk.eta (p := w), connectedComponent_prod, mem_prod,
        PreconnectedSpace.connectedComponent_eq_univ]
      exact and_iff_right (mem_univ _)
  simp only [hcc]
  refine and_congr_right fun _ => and_congr_left' ⟨fun h w w' hw => ?_, fun h x₀ => ?_⟩
  · obtain ⟨base, hb⟩ := h w.2
    rw [hb w mem_connectedComponent, hb w' hw, base.le_iff_le]
    rfl
  · choose x hx hxp using fun p : X.toStratifiedSpace.strat '' connectedComponent x₀ => p.2
    have hle : ∀ w w' : E × X.carrier, w.2 ∈ connectedComponent x₀ →
        w'.2 ∈ connectedComponent x₀ →
        (Y.toStratifiedSpace.strat (f w) ≤ Y.toStratifiedSpace.strat (f w') ↔
          X.toStratifiedSpace.strat w.2 ≤ X.toStratifiedSpace.strat w'.2) := fun w w' hw hw' =>
      h w w' (connectedComponent_eq hw ▸ hw')
    refine ⟨OrderEmbedding.ofMapLEIff (fun p => Y.toStratifiedSpace.strat (f (0, x p)))
      fun p q => ?_, fun z hz => ?_⟩
    · refine (hle _ _ (hx p) (hx q)).trans ?_
      rw [hxp p, hxp q]
      rfl
    · have hp := hxp ⟨_, mem_image_of_mem X.toStratifiedSpace.strat hz⟩
      exact le_antisymm ((hle _ _ hz (hx _)).2 hp.ge) ((hle _ _ (hx _) hz).2 hp.le)

end Supplements

open Supplements

namespace Topology

/-- A conically smooth map paired with a linear function of the Euclidean coordinate of the
source. -/
theorem ConicalLevel.SmoothOn.pair {Y Z : StratifiedSpace.{0}} {a : ConicallySmoothStructure Y}
    {b : ConicallySmoothStructure Z} [CompactSpace Y.carrier] {E F M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {U : Set (E × OpenCone Y.carrier)}
    {g : E × OpenCone Y.carrier → F × OpenCone Z.carrier}
    (h : conicallySmoothLevel.SmoothOn a b E F U g) (π : E →L[ℝ] M) :
    conicallySmoothLevel.SmoothOn a b E (M × F) U fun z => ((π z.1, (g z).1), (g z).2) :=
  ((h.lift (ContinuousLinearEquiv.refl ℝ (M × E)) (ContinuousLinearEquiv.refl ℝ (M × F))).comp
    (Conical.smoothOn_base a (U := U) (u := fun p => (π p, p)) isOpen_univ
      (π.contDiff.prodMk contDiff_id).contDiffOn (mapsTo_univ _ _))
    fun _ hz => hz).congr fun _ _ => rfl

variable {X Y Z : ConicallySmoothStratifiedSpace} {E E' : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem IsConicallySmoothFamilyOn.congr {S : Set (E × X.carrier)}
    {f f' : E × X.carrier → Y.carrier} (h : IsConicallySmoothFamilyOn E S f)
    (he : EqOn f' f S) : IsConicallySmoothFamilyOn E S f' := by
  intro φ hφ ψ hψ g hg
  have hset : S ∩ f' ⁻¹' range ψ.map = S ∩ f ⁻¹' range ψ.map := by
    ext z
    exact and_congr_right fun hz => by rw [mem_preimage, mem_preimage, he hz]
  rw [hset] at hg ⊢
  exact h φ hφ ψ hψ g fun x hx => (hg hx).trans (he hx.1)

theorem continuous_prodMap {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace}
    (hφ : φ ∈ X.charts) : Continuous (φ.prodMap E) :=
  continuous_fst.fst.prodMk ((X.str.isOpenEmbedding_map hφ).continuous.comp
    (continuous_fst.snd.prodMk continuous_snd))

/-- The projection is a smooth family. -/
theorem isConicallySmoothFamilyOn_snd (S : Set (E × X.carrier)) :
    IsConicallySmoothFamilyOn E S (fun z : E × X.carrier => z.2) := by
  intro φ hφ ψ hψ g hg
  have := X.str.compactSpace_link hφ
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have h := (smoothOn_transition X.str hφ hψ (Function.invFun ψ.map ∘ φ.map)
    (φ.map ⁻¹' range ψ.map) fun y hy => Function.invFun_eq hy).comp
      (Conical.smoothOn_base φ.str (U := φ.prodMap E ⁻¹' (S ∩ Prod.snd ⁻¹' range ψ.map))
        (u := fun p : E × EuclideanSpace ℝ (Fin φ.dim) => p.2) isOpen_univ
        contDiff_snd.contDiffOn (mapsTo_univ _ _)) fun z hz => hz.2
  refine h.congr fun z hz => (X.str.isOpenEmbedding_map hψ).injective ((hg hz).trans ?_)
  exact (Function.invFun_eq hz.2).symm

/-- A map that is conically smooth in charts is a smooth family, constant in the parameter. -/
theorem IsConicallySmoothInCharts.isConicallySmoothFamilyOn {f : X.carrier → Y.carrier}
    (hf : IsConicallySmoothInCharts f) (hfc : Continuous f)
    (hs : ∀ x x', X.toStratifiedSpace.strat x = X.toStratifiedSpace.strat x' →
      Y.toStratifiedSpace.strat (f x) = Y.toStratifiedSpace.strat (f x')) :
    IsConicallySmoothFamilyOn E univ fun z : E × X.carrier => f z.2 := by
  intro φ hφ ψ hψ g hg
  have := X.str.compactSpace_link hφ
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have h := (hf.smoothOn hfc hs hφ hψ (g := Function.invFun ψ.map ∘ f ∘ φ.map)
    fun y hy => Function.invFun_eq hy).comp
      (Conical.smoothOn_base φ.str
        (U := φ.prodMap E ⁻¹' (univ ∩ (fun z : E × X.carrier => f z.2) ⁻¹' range ψ.map))
        (u := fun p : E × EuclideanSpace ℝ (Fin φ.dim) => p.2) isOpen_univ
        contDiff_snd.contDiffOn (mapsTo_univ _ _)) fun z hz => hz.2
  refine h.congr fun z hz => (Y.str.isOpenEmbedding_map hψ).injective ((hg hz).trans ?_)
  exact (Function.invFun_eq hz.2).symm

/-- A member of a smooth family is conically smooth in charts. -/
theorem IsConicallySmoothFamilyOn.isConicallySmoothInCharts {f : E × X.carrier → Y.carrier}
    (hf : IsConicallySmoothFamilyOn E univ f) (hfc : Continuous fun x => f (0, x)) :
    IsConicallySmoothInCharts fun x => f (0, x) := by
  refine isConicallySmoothInCharts_of_smoothOn hfc fun φ hφ ψ hψ g hg => ?_
  have := X.str.compactSpace_link hφ
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  refine ((hf φ hφ ψ hψ (Function.invFun ψ.map ∘ f ∘ φ.prodMap E)
    fun z hz => Function.invFun_eq hz.2).comp
      (Conical.smoothOn_base φ.str (u := fun p : EuclideanSpace ℝ (Fin φ.dim) => ((0 : E), p))
        isOpen_univ (contDiff_const.prodMk contDiff_id).contDiffOn (mapsTo_univ _ _))
      fun z hz => ⟨mem_univ _, hz⟩).congr fun z hz =>
        (Y.str.isOpenEmbedding_map hψ).injective ((hg hz).trans ?_)
  exact (Function.invFun_eq (hz : f (0, φ.map z) ∈ range ψ.map)).symm

/-- Families compose parameter by parameter. -/
theorem IsConicallySmoothFamilyOn.comp {S : Set (E × X.carrier)} {T : Set (E × Y.carrier)}
    {f : E × X.carrier → Y.carrier} {g : E × Y.carrier → Z.carrier}
    (hg : IsConicallySmoothFamilyOn E T g) (hf : IsConicallySmoothFamilyOn E S f)
    (hfc : ContinuousOn f S) (hST : ∀ z ∈ S, (z.1, f z) ∈ T) :
    IsConicallySmoothFamilyOn E S fun z => g (z.1, f z) := by
  intro φ hφ χ hχ h hh
  have := X.str.compactSpace_link hφ
  refine ConicalLevel.SmoothOn.of_local fun x hx => ?_
  obtain ⟨ψ, hψ, hxψ⟩ := Y.str.exists_mem_range_map (f (φ.prodMap E x))
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hfc _ (Y.str.isOpenEmbedding_map hψ).isOpen_range
  refine ⟨φ.prodMap E ⁻¹' O, hO.preimage (continuous_prodMap hφ),
    (hOeq.subset ⟨hxψ, hx.1⟩).1, ?_⟩
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin χ.dim) × OpenCone χ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  let l := Function.invFun ψ.map ∘ f ∘ φ.prodMap E
  let m := Function.invFun χ.map ∘ g ∘ ψ.prodMap E
  have hsub : ∀ y ∈ φ.prodMap E ⁻¹' (S ∩ (fun z => g (z.1, f z)) ⁻¹' range χ.map) ∩
      φ.prodMap E ⁻¹' O, φ.prodMap E y ∈ S ∩ f ⁻¹' range ψ.map := fun y hy =>
    ⟨hy.1.1, (hOeq.symm.subset ⟨hy.2, hy.1.1⟩).1⟩
  have hl : ∀ y ∈ φ.prodMap E ⁻¹' (S ∩ f ⁻¹' range ψ.map),
      ψ.map (l y) = f (φ.prodMap E y) := fun y hy => Function.invFun_eq hy.2
  have hls := hf φ hφ ψ hψ l hl
  have hms := hg ψ hψ χ hχ m fun y hy => Function.invFun_eq hy.2
  have hpair := hls.pair (ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ (Fin φ.dim)))
  have key : ∀ y ∈ φ.prodMap E ⁻¹' (S ∩ f ⁻¹' range ψ.map),
      ψ.prodMap E ((y.1.1, (l y).1), (l y).2) = (y.1.1, f (φ.prodMap E y)) := fun y hy =>
    Prod.ext rfl (hl y hy)
  refine ((hms.comp (hpair.mono hsub) fun y hy => ?_)).congr fun y hy =>
    (Z.str.isOpenEmbedding_map hχ).injective ((hh hy.1).trans ?_)
  · show ψ.prodMap E ((y.1.1, (l y).1), (l y).2) ∈ T ∩ g ⁻¹' range χ.map
    rw [key y (hsub y hy)]
    exact ⟨hST _ hy.1.1, hy.1.2⟩
  · show g (y.1.1, f (φ.prodMap E y)) =
      χ.map (Function.invFun χ.map (g (ψ.prodMap E ((y.1.1, (l y).1), (l y).2))))
    rw [key y (hsub y hy)]
    exact (Function.invFun_eq hy.1.2).symm

/-- Families pull back along smooth maps of the parameters. -/
theorem IsConicallySmoothFamilyOn.pullback {S : Set (E × X.carrier)}
    {f : E × X.carrier → Y.carrier} (hf : IsConicallySmoothFamilyOn E S f) {A : E' → E}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    IsConicallySmoothFamilyOn E' ((fun z => (A z.1, z.2)) ⁻¹' S) fun z => f (A z.1, z.2) := by
  intro φ hφ ψ hψ g hg
  have := X.str.compactSpace_link hφ
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have h := (hf φ hφ ψ hψ (Function.invFun ψ.map ∘ f ∘ φ.prodMap E)
    fun y hy => Function.invFun_eq hy.2).comp
      (Conical.smoothOn_base φ.str
        (U := φ.prodMap E' ⁻¹'
          ((fun z => (A z.1, z.2)) ⁻¹' S ∩ (fun z => f (A z.1, z.2)) ⁻¹' range ψ.map))
        (u := fun p : E' × EuclideanSpace ℝ (Fin φ.dim) => (A p.1, p.2)) isOpen_univ
        ((hA.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (mapsTo_univ _ _)) fun z hz => hz
  refine h.congr fun z hz => (Y.str.isOpenEmbedding_map hψ).injective ((hg hz).trans ?_)
  exact (Function.invFun_eq hz.2).symm

/-- A left inverse of an open embedding over the parameters is continuous on the image. -/
theorem continuousOn_inverse {f : E × X.carrier → Y.carrier}
    (hf : IsOpenEmbedding fun z => (z.1, f z)) {k : E × Y.carrier → X.carrier}
    (hk : ∀ z, k (z.1, f z) = z.2) :
    ContinuousOn k (range fun z => (z.1, f z)) := by
  rintro _ ⟨z, rfl⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [← hf.continuousAt_iff (g := k)]
  exact continuousAt_snd.congr (Eventually.of_forall fun w => (hk w).symm)

/-- An open embedding over the parameters has a left inverse. -/
theorem exists_inverse {f : E × X.carrier → Y.carrier} (hf : IsOpenEmbedding fun z => (z.1, f z))
    (d : E × Y.carrier → X.carrier) : ∃ k : E × Y.carrier → X.carrier, ∀ z, k (z.1, f z) = z.2 :=
  ⟨Function.extend (fun z => (z.1, f z)) Prod.snd d, fun z => hf.injective.extend_apply _ _ z⟩

/-- The identity family. -/
theorem isOpenEmbeddingFamily_id :
    IsOpenEmbeddingFamily E (fun z : E × X.carrier => z.2) :=
  isOpenEmbeddingFamily_iff.2 ⟨IsOpenEmbedding.id, fun _ _ _ => Iff.rfl,
    isConicallySmoothFamilyOn_snd univ, fun _ hk =>
      (isConicallySmoothFamilyOn_snd _).congr fun z _ => hk z⟩

/-- Families of open embeddings compose. -/
theorem IsOpenEmbeddingFamily.comp {f : E × X.carrier → Y.carrier}
    {g : E × Y.carrier → Z.carrier} (hg : IsOpenEmbeddingFamily E g)
    (hf : IsOpenEmbeddingFamily E f) :
    IsOpenEmbeddingFamily E fun z => g (z.1, f z) := by
  obtain ⟨hfe, hfl, hfs, hfk⟩ := isOpenEmbeddingFamily_iff.1 hf
  obtain ⟨hge, hgl, hgs, hgk⟩ := isOpenEmbeddingFamily_iff.1 hg
  refine isOpenEmbeddingFamily_iff.2 ⟨hge.comp hfe, fun w w' hw =>
      (hgl _ _ (hfe.continuous.mapsTo_connectedComponent w hw)).trans (hfl w w' hw),
    hgs.comp hfs (continuous_snd.comp hfe.continuous).continuousOn fun _ _ => mem_univ _,
    fun k hk => ?_⟩
  rcases isEmpty_or_nonempty X.carrier with hX | hX
  · intro φ hφ ψ hψ
    exact (hX.false (ψ.map (0, OpenCone.apex))).elim
  rcases isEmpty_or_nonempty Y.carrier with hY | hY
  · exact (hY.false (f (0, Classical.arbitrary X.carrier))).elim
  obtain ⟨kg, hkg⟩ := exists_inverse hge fun _ => Classical.arbitrary Y.carrier
  obtain ⟨kf, hkf⟩ := exists_inverse hfe fun _ => Classical.arbitrary X.carrier
  have hRsub : (range fun z => (z.1, g (z.1, f z))) ⊆ range fun z => (z.1, g z) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨(z.1, f z), rfl⟩
  have hmaps : ∀ w ∈ range (fun z => (z.1, g (z.1, f z))),
      (w.1, kg w) ∈ range fun z => (z.1, f z) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨z, Prod.ext rfl (hkg (z.1, f z)).symm⟩
  refine (((hfk kf hkf).comp (fun φ hφ ψ hψ l hl => ?_) ((continuousOn_inverse hge hkg).mono hRsub)
    hmaps)).congr ?_
  · have := Z.str.compactSpace_link hφ
    have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    refine ((hgk kg hkg φ hφ ψ hψ (Function.invFun ψ.map ∘ kg ∘ φ.prodMap E)
      fun y hy => Function.invFun_eq hy.2).mono fun y hy => ⟨hRsub hy.1, hy.2⟩).congr fun y hy => ?_
    exact (Y.str.isOpenEmbedding_map hψ).injective ((hl hy).trans (Function.invFun_eq hy.2).symm)
  · rintro _ ⟨z, rfl⟩
    show k (z.1, g (z.1, f z)) = kf (z.1, kg (z.1, g (z.1, f z)))
    rw [hk, hkg (z.1, f z), hkf]

/-- Families of open embeddings pull back along smooth maps of the parameters. -/
theorem IsOpenEmbeddingFamily.pullback {f : E × X.carrier → Y.carrier}
    (hf : IsOpenEmbeddingFamily E f) {A : E' → E} (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    IsOpenEmbeddingFamily E' fun z => f (A z.1, z.2) := by
  obtain ⟨hfe, hfl, hfs, hfk⟩ := isOpenEmbeddingFamily_iff.1 hf
  have hrange : ∀ w : E' × Y.carrier, w ∈ range (fun z : E' × X.carrier => (z.1, f (A z.1, z.2))) ↔
      (A w.1, w.2) ∈ range fun z => (z.1, f z) := fun w => by
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(A z.1, z.2), rfl⟩
    · rintro ⟨⟨t, x⟩, h⟩
      obtain ⟨ht, hx⟩ := Prod.mk.inj h
      refine ⟨(w.1, x), Prod.ext rfl ?_⟩
      show f (A w.1, x) = w.2
      rw [← ht]
      exact hx
  have hAc : Continuous fun w : E' × Y.carrier => (A w.1, w.2) :=
    (hA.continuous.comp continuous_fst).prodMk continuous_snd
  have hemb : IsOpenEmbedding fun z : E' × X.carrier => (z.1, f (A z.1, z.2)) := by
    refine .of_continuous_injective_isOpenMap (continuous_fst.prodMk ((continuous_snd.comp
      hfe.continuous).comp ((hA.continuous.comp continuous_fst).prodMk continuous_snd)))
      (fun z z' h => ?_) fun W hW => ?_
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h3 := hfe.injective (a₁ := (A z.1, z.2)) (a₂ := (A z'.1, z'.2))
        (Prod.ext (congrArg A h1) h2)
      exact Prod.ext h1 (congrArg Prod.snd h3 :)
    · rcases W.eq_empty_or_nonempty with rfl | ⟨z₀, -⟩
      · simp
      obtain ⟨k, hk⟩ := exists_inverse hfe fun _ => z₀.2
      have himage : (fun z : E' × X.carrier => (z.1, f (A z.1, z.2))) '' W =
          {w | (A w.1, w.2) ∈ range fun z => (z.1, f z)} ∩
            (fun w => (w.1, k (A w.1, w.2))) ⁻¹' W := by
        ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨(hrange _).1 ⟨z, rfl⟩, ?_⟩
          show (z.1, k (A z.1, f (A z.1, z.2))) ∈ W
          rwa [hk (A z.1, z.2)]
        · rintro ⟨h1, h2⟩
          obtain ⟨⟨t, x⟩, rfl⟩ := (hrange w).2 h1
          refine ⟨(t, x), ?_, rfl⟩
          have h3 : (t, k (A t, f (A t, x))) ∈ W := h2
          rwa [hk (A t, x)] at h3
      rw [himage]
      exact ((continuous_fst.continuousOn).prodMk ((continuousOn_inverse hfe hk).comp
        hAc.continuousOn fun w hw => hw)).isOpen_inter_preimage
          (hfe.isOpen_range.preimage hAc) hW
  refine isOpenEmbeddingFamily_iff.2 ⟨hemb, fun w w' hw => hfl (A w.1, w.2) (A w'.1, w'.2)
    (((hA.continuous.comp continuous_fst).prodMk continuous_snd).mapsTo_connectedComponent w hw),
    hfs.pullback hA, fun k hk => ?_⟩
  obtain ⟨k0, hk0⟩ := exists_inverse hfe fun w => k (0, w.2)
  have h := (hfk k0 hk0).pullback hA
  rw [show (range fun z : E' × X.carrier => (z.1, f (A z.1, z.2))) =
    (fun z : E' × Y.carrier => (A z.1, z.2)) ⁻¹' range (fun z => (z.1, f z)) from
      Set.ext hrange]
  refine h.congr fun w hw => ?_
  obtain ⟨⟨t, x⟩, rfl⟩ := (hrange w).2 hw
  exact (hk (t, x)).trans (hk0 (A t, x)).symm

/-- Each member of a family is an open embedding of the underlying spaces. -/
theorem IsOpenEmbeddingFamily.isOpenEmbedding {f : E × X.carrier → Y.carrier}
    (hf : IsOpenEmbeddingFamily E f) [Subsingleton E] (t : E) :
    IsOpenEmbedding fun x => f (t, x) := by
  let e : X.carrier ≃ₜ E × X.carrier :=
    { toFun := fun x => (t, x)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext (Subsingleton.elim _ _) rfl }
  let e' : E × Y.carrier ≃ₜ Y.carrier :=
    { toFun := Prod.snd
      invFun := fun y => (t, y)
      left_inv := fun z => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl }
  exact e'.isOpenEmbedding.comp (hf.1.comp e.isOpenEmbedding)

/-- A family over a point which lies over a map of the whole posets, reflecting the order between
the strata met, gives a conically smooth open embedding. -/
theorem IsOpenEmbeddingFamily.isConicallySmoothOpenEmbedding {f : E × X.carrier → Y.carrier}
    (hf : IsOpenEmbeddingFamily E f) [Subsingleton E]
    (F : StratifiedHom X.toStratifiedSpace.strat Y.toStratifiedSpace.strat)
    (hF : ∀ x, F.toContinuousMap x = f (0, x))
    (hle : ∀ x x', Y.toStratifiedSpace.strat (f (0, x)) ≤ Y.toStratifiedSpace.strat (f (0, x')) →
      X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x') :
    IsConicallySmoothOpenEmbedding fun x => f (0, x) := by
  obtain ⟨hfe, -, hfs, hfk⟩ := hf
  let e : X.carrier ≃ₜ E × X.carrier :=
    { toFun := fun x => (0, x)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext (Subsingleton.elim _ _) rfl }
  let e' : E × Y.carrier ≃ₜ Y.carrier :=
    { toFun := Prod.snd
      invFun := fun y => (0, y)
      left_inv := fun z => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl }
  have hopen : IsOpenEmbedding fun x => f (0, x) :=
    e'.isOpenEmbedding.comp (hfe.comp e.isOpenEmbedding)
  refine isConicallySmoothOpenEmbedding_of_localInverse
    ⟨⟨F, funext hF⟩, hfs.isConicallySmoothInCharts hopen.continuous⟩ hopen hle fun x => ?_
  obtain ⟨φ, hφ, hxφ⟩ := X.str.exists_mem_range_map x
  obtain ⟨ψ, hψ, hxψ⟩ := Y.str.exists_mem_range_map (f (0, x))
  obtain ⟨k, hk⟩ := exists_inverse hfe fun _ => x
  have := Y.str.compactSpace_link hψ
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  let U := ψ.map ⁻¹' ((fun x => f (0, x)) '' range φ.map)
  have hval : ∀ z ∈ U, k (0, ψ.map z) ∈ range φ.map ∧ f (0, k (0, ψ.map z)) = ψ.map z := by
    rintro z ⟨w, hw, hwz⟩
    rw [← hwz, hk (0, w)]
    exact ⟨hw, rfl⟩
  refine ⟨φ, hφ, ψ, hψ, U, fun z => Function.invFun φ.map (k (0, ψ.map z)),
    (hopen.isOpenMap _ (X.str.isOpenEmbedding_map hφ).isOpen_range).preimage
      (Y.str.isOpenEmbedding_map hψ).continuous, ?_, fun z hz => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hxψ
    exact ⟨c, ⟨x, hxφ, hc.symm⟩, hc⟩
  · show f (0, φ.map (Function.invFun φ.map (k (0, ψ.map z)))) = ψ.map z
    rw [Function.invFun_eq (hval z hz).1]
    exact (hval z hz).2
  · have h0 : ∀ z, ψ.prodMap E z = (0, ψ.map (z.1.2, z.2)) := fun z =>
      Prod.ext (Subsingleton.elim _ _) rfl
    refine ((hfk k hk ψ hψ φ hφ (fun z => Function.invFun φ.map (k (ψ.prodMap E z)))
      fun z hz => Function.invFun_eq hz.2).comp
      (Conical.smoothOn_base ψ.str (U := U)
        (u := fun p : EuclideanSpace ℝ (Fin ψ.dim) => ((0 : E), p))
        isOpen_univ (contDiff_const.prodMk contDiff_id).contDiffOn (mapsTo_univ _ _))
      fun z hz => ?_).congr fun z _ => rfl
    exact ⟨⟨(0, k (0, ψ.map z)), Prod.ext rfl (hval z hz).2⟩, (hval z hz).1⟩

/-- On a component a member of a family compares the strata as its source does. -/
theorem IsOpenEmbeddingFamily.strat_le_iff {f : E × X.carrier → Y.carrier}
    (hf : IsOpenEmbeddingFamily E f) (t : E) {a b : X.carrier} (h : b ∈ connectedComponent a) :
    Y.toStratifiedSpace.strat (f (t, a)) ≤ Y.toStratifiedSpace.strat (f (t, b)) ↔
      X.toStratifiedSpace.strat a ≤ X.toStratifiedSpace.strat b :=
  (isOpenEmbeddingFamily_iff.1 hf).2.1 (t, a) (t, b)
    ((Continuous.prodMk_right t).mapsTo_connectedComponent a h)

/-- If the target has one stratum then the strata of the source are locally constant. -/
theorem IsOpenEmbeddingFamily.isLocallyConstant_strat {f : E × X.carrier → Y.carrier}
    (hf : IsOpenEmbeddingFamily E f) (h : (range Y.toStratifiedSpace.strat).Subsingleton) :
    IsLocallyConstant X.toStratifiedSpace.strat := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun x =>
    ⟨connectedComponent x, isOpen_connectedComponent, mem_connectedComponent, fun y hy => ?_⟩
  exact le_antisymm
    ((hf.strat_le_iff 0 (connectedComponent_eq hy ▸ mem_connectedComponent)).1
      (h ⟨_, rfl⟩ ⟨_, rfl⟩).le)
    ((hf.strat_le_iff 0 hy).1 (h ⟨_, rfl⟩ ⟨_, rfl⟩).le)

/-- A family is constant on strata along connected pieces: a connected set of parameters and
points of one stratum goes into one stratum. -/
theorem IsOpenEmbeddingFamily.strat_apply_eq {f : E × X.carrier → Y.carrier}
    (hf : IsOpenEmbeddingFamily E f) {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (c : C(T, E × X.carrier))
    (hc : ∀ a b, X.toStratifiedSpace.strat (c a).2 = X.toStratifiedSpace.strat (c b).2) (a b : T) :
    Y.toStratifiedSpace.strat (f (c a)) = Y.toStratifiedSpace.strat (f (c b)) := by
  have h := (isOpenEmbeddingFamily_iff.1 hf).2.1
  have hc' : ∀ r s, c s ∈ connectedComponent (c r) := fun r s =>
    c.continuous.mapsTo_connectedComponent r
      (PreconnectedSpace.connectedComponent_eq_univ r ▸ mem_univ s)
  exact le_antisymm ((h _ _ (hc' a b)).2 (hc a b).le) ((h _ _ (hc' b a)).2 (hc b a).le)

end Topology
