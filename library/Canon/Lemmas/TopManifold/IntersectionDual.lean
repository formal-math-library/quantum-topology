/-
The intersection with a framed surface as a functional on the second homology.
-/
import Canon.Lemmas.SingularHomology.EuclideanLocal
import Canon.Lemmas.SingularHomology.SurfaceClassPieces
import Canon.Lemmas.SingularHomology.SurfaceLocalClass
import Canon.Lemmas.SingularHomology.ZeroSetLocalDegree
import Canon.Lemmas.SingularHomology.ZeroSetPairing
import Canon.TopManifold.FramedSurface
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The functional dual to a surface met once transversely

A compact surface `T` with a product neighbourhood `T × ℝ²` in a Hausdorff space `W` gives a
homomorphism on `H₂(W; ℤ)`, the intersection number with `T` read in the normal plane.  It
kills the classes from spaces mapping off `T`, the class of `T` itself, which is pushed off along
the framing, and takes the value `±1` on a connected surface that meets `T` once transversely.

## Main results

* `TopManifold.exists_transverse_coordinates`: coordinates on all of `ℝ² × ℝ²` at a meeting point.
* `TopManifold.exists_intersectionFunctional`: the homomorphism with the three properties.
-/

open CategoryTheory hiding IsConnected
open Set Topology AlgebraicTopology Metric

noncomputable section

namespace TopManifold

variable {W : Type} [TopologicalSpace W]

/-- Near their meeting point two surfaces meeting once transversely are the two factors of
`ℝ² × ℝ²`, inside any given neighbourhood of it. -/
theorem exists_transverse_coordinates {S T : Set W} (h : MeetOnceTransversely S T) :
    ∃ p : W, S ∩ T = {p} ∧ ∀ U : Set W, IsOpen U → p ∈ U →
      ∃ e : C((Fin 2 → ℝ) × (Fin 2 → ℝ), W), IsOpenEmbedding e ∧ range e ⊆ U ∧ e 0 = p ∧
        ∀ z, (e z ∈ S ↔ z.2 = 0) ∧ (e z ∈ T ↔ z.1 = 0) := by
  obtain ⟨p, hp, Φ, hps, hS, hT⟩ := h
  refine ⟨p, hp, fun U hU hpU => ?_⟩
  have hmem : ∀ {A : Set W} {P : Set (EuclideanSpace ℝ (Fin 4))},
      Φ '' (Φ.source ∩ A) = Φ.target ∩ P → ∀ y ∈ Φ.target, (Φ.symm y ∈ A ↔ y ∈ P) := by
    intro A P hAP y hy
    refine ⟨fun h => Φ.right_inv hy ▸ (hAP.le ⟨_, ⟨Φ.map_target hy, h⟩, rfl⟩).2, fun h => ?_⟩
    obtain ⟨a, ⟨ha, haA⟩, rfl⟩ := hAP.ge ⟨hy, h⟩
    rwa [Φ.left_inv ha]
  have hp0 : Φ p = 0 := by
    have hpm : p ∈ S ∩ T := hp ▸ rfl
    have h1 := (hS.le ⟨p, ⟨hps, hpm.1⟩, rfl⟩).2
    have h2 := (hT.le ⟨p, ⟨hps, hpm.2⟩, rfl⟩).2
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (Φ.isOpen_inter_preimage_symm hU) 0
    ⟨hp0 ▸ Φ.map_source hps, show Φ.symm 0 ∈ U by rw [← hp0, Φ.left_inv hps]; exact hpU⟩
  let P : (Fin 2 → ℝ) × (Fin 2 → ℝ) ≃ₜ EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun q => !₂[q.1 0, q.1 1, q.2 0, q.2 1]
      invFun := fun y => (![y 0, y 1], ![y 2, y 3])
      left_inv := fun q => Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)
      right_inv := fun y => PiLp.ext fun i => by fin_cases i <;> rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let B := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 4)) r
  have hBt : ∀ y, B y ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) r := fun y =>
    OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin 4)) hr ▸
      B.map_source (by simp [B])
  have hB : IsOpenEmbedding B :=
    B.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hBcoord : ∀ y i, B y i = 0 ↔ y i = 0 := fun y i => by
    have hs : (√(1 + ‖y‖ ^ 2))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_ne_zero'.2 (by positivity))
    simp [B, OpenPartialHomeomorph.univBall, hr, OpenPartialHomeomorph.univUnitBall_apply,
      OpenPartialHomeomorph.unitBallBall, hr.ne', hs]
  let f : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Φ.target := fun z => ⟨B (P z), (hball (hBt _)).1⟩
  have hf : IsOpenEmbedding f :=
    IsOpenEmbedding.of_comp f Φ.open_target.isOpenEmbedding_subtypeVal
      (hB.comp P.isOpenEmbedding)
  have he : IsOpenEmbedding fun z => Φ.symm (B (P z)) :=
    Φ.symm.isOpenEmbedding_restrict.comp hf
  refine ⟨⟨_, he.continuous⟩, he, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · rintro _ ⟨z, rfl⟩
    exact (hball (hBt _)).2
  · have h0 : B (P 0) = 0 := by
      refine PiLp.ext fun i => (hBcoord _ i).2 ?_
      fin_cases i <;> rfl
    show Φ.symm (B (P 0)) = p
    rw [h0, ← hp0, Φ.left_inv hps]
  · refine (hmem hS _ (hball (hBt _)).1).trans ?_
    show B (P z) 2 = 0 ∧ B (P z) 3 = 0 ↔ z.2 = 0
    rw [hBcoord, hBcoord, funext_iff, Fin.forall_fin_two]
    rfl
  · refine (hmem hT _ (hball (hBt _)).1).trans ?_
    show B (P z) 0 = 0 ∧ B (P z) 1 = 0 ↔ z.1 = 0
    rw [hBcoord, hBcoord, funext_iff, Fin.forall_fin_two]
    rfl

variable [T2Space W] {T : Set W} {ν : T × EuclideanSpace ℝ (Fin 2) → W}

omit [T2Space W] in
/-- The normal coordinate of a product neighbourhood vanishes on the surface alone. -/
theorem image_normal_eq_zero (hν : IsOpenEmbedding ν) (h0 : ∀ t : T, ν (t, 0) = t) :
    Subtype.val '' {y : range ν | WithLp.ofLp (hν.isEmbedding.toHomeomorph.symm y).2 = 0} = T := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨⟨t, v⟩, rfl⟩ := hν.isEmbedding.toHomeomorph.surjective y
    rw [mem_ofPred_eq, Homeomorph.symm_apply_apply, WithLp.ofLp_eq_zero] at hy
    show ν (t, v) ∈ T
    rw [show v = 0 from hy, h0]
    exact t.2
  · intro hx
    refine ⟨hν.isEmbedding.toHomeomorph (⟨x, hx⟩, 0), ?_, h0 ⟨x, hx⟩⟩
    rw [mem_ofPred_eq, Homeomorph.symm_apply_apply]
    rfl

/-- The chart of a product neighbourhood: the normal coordinate, vanishing on the surface. -/
def tubeChart (hT : IsCompact T) (hν : IsOpenEmbedding ν) (h0 : ∀ t : T, ν (t, 0) = t) :
    ZeroSetChart W (Fin 2 → ℝ) where
  nhd := range ν
  isOpen_nhd := hν.isOpen_range
  toMap := ⟨fun x => WithLp.ofLp (hν.isEmbedding.toHomeomorph.symm x).2,
    (PiLp.continuous_ofLp 2 _).comp
      (continuous_snd.comp hν.isEmbedding.toHomeomorph.symm.continuous)⟩
  isClosed_zeroSet := (image_normal_eq_zero hν h0).symm ▸ hT.isClosed

/-- The surface is the zero set of its chart. -/
theorem zeroSet_tubeChart (hT : IsCompact T) (hν : IsOpenEmbedding ν)
    (h0 : ∀ t : T, ν (t, 0) = t) : (tubeChart hT hν h0).zeroSet = T :=
  image_normal_eq_zero hν h0

/-- The chart reads the normal coordinate. -/
theorem tubeChart_apply (hT : IsCompact T) (hν : IsOpenEmbedding ν)
    (h0 : ∀ t : T, ν (t, 0) = t) (q : T × EuclideanSpace ℝ (Fin 2))
    (h : ν q ∈ (tubeChart hT hν h0).nhd) :
    (tubeChart hT hν h0).toMap ⟨ν q, h⟩ = WithLp.ofLp q.2 :=
  congrArg (fun a => WithLp.ofLp a.2) (hν.isEmbedding.toHomeomorph.symm_apply_apply q)

/-- A relative class in the plane at `0` survives the normal coordinate of a surface along a
complementary coordinate plane: the induced map is surjective. -/
theorem surjective_map_toMap_comp_transverse (hT : IsCompact T) (hν : IsOpenEmbedding ν)
    (h0 : ∀ t : T, ν (t, 0) = t) (e : C((Fin 2 → ℝ) × (Fin 2 → ℝ), W))
    (he : IsOpenEmbedding e) (hsub : range e ⊆ range ν) (hmem : e 0 ∈ T)
    (hTe : ∀ z, e z ∈ T ↔ z.1 = 0) (g : C(Fin 2 → ℝ, Fin 2 → ℝ))
    (hg : ∀ a, g a = (tubeChart hT hν h0).toMap ⟨e (a, 0), hsub (mem_range_self _)⟩)
    (hgm : MapsTo g ({0}ᶜ : Set (Fin 2 → ℝ)) ({0}ᶜ : Set (Fin 2 → ℝ))) (k : ℕ) :
    Function.Surjective (relativeHomology.map ℤ g (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) hgm k).hom := by
  set c := tubeChart hT hν h0
  let B : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := {z | z.1 ≠ 0}
  let F : C((Fin 2 → ℝ) × (Fin 2 → ℝ), Fin 2 → ℝ) :=
    ⟨fun z => c.toMap ⟨e z, hsub (mem_range_self z)⟩,
      c.toMap.continuous.comp (e.continuous.subtype_mk _)⟩
  let j : C(Fin 2 → ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) := ⟨fun a => (a, 0), by fun_prop⟩
  have hj : MapsTo j ({0}ᶜ : Set (Fin 2 → ℝ)) B := fun a ha => ha
  have hF : MapsTo F B ({0}ᶜ : Set (Fin 2 → ℝ)) := fun z hz hFz => by
    refine hz ((hTe z).1 ?_)
    rw [← zeroSet_tubeChart hT hν h0]
    exact ⟨⟨e z, hsub (mem_range_self z)⟩, hFz, rfl⟩
  rw [relativeHomology.map_congr ℤ (f := g) (g := F.comp j) (ContinuousMap.ext hg) (subset_univ _)
      (subset_univ _) (mapsTo_univ _ _) hgm (mapsTo_univ _ _) (hF.comp hj) k,
    relativeHomology.map_comp ℤ j F (subset_univ _) (subset_univ B) (subset_univ _)
      (mapsTo_univ _ _) hj (mapsTo_univ _ _) hF k, ModuleCat.hom_comp, LinearMap.coe_comp]
  refine Function.Surjective.comp ?_ ?_
  · -- the normal coordinate has a section near the meeting point
    have hline : Continuous fun v : Fin 2 → ℝ =>
        ((⟨e 0, hmem⟩ : T), (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 2))) := by fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
      (he.isOpen_range.preimage (hν.continuous.comp hline)) 0
      (show ν (⟨e 0, hmem⟩, WithLp.toLp 2 0) ∈ range e from
        ⟨0, (h0 ⟨e 0, hmem⟩).symm.trans (by rw [WithLp.toLp_zero])⟩)
    let σ : C(Fin 2 → ℝ, Fin 2 → ℝ) := ⟨fun v => (δ / (1 + ‖v‖)) • v,
      ((continuous_const (y := δ)).div ((continuous_const (y := (1 : ℝ))).add continuous_norm)
        fun v => (add_pos_of_pos_of_nonneg one_pos (norm_nonneg v)).ne').smul continuous_id⟩
    have hσb : ∀ v, σ v ∈ ball (0 : Fin 2 → ℝ) δ := fun v => by
      show (δ / (1 + ‖v‖)) • v ∈ _
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    have hσm : MapsTo σ ({0}ᶜ : Set (Fin 2 → ℝ)) {0}ᶜ := fun v hv h =>
      hv ((smul_eq_zero.1 h).resolve_left (by positivity))
    let s : C(Fin 2 → ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
      ⟨fun v => he.isEmbedding.toHomeomorph.symm
        ⟨ν (⟨e 0, hmem⟩, WithLp.toLp 2 (σ v)), hball (hσb v)⟩,
        he.isEmbedding.toHomeomorph.symm.continuous.comp
          ((hν.continuous.comp (by fun_prop)).subtype_mk _)⟩
    have hes : ∀ v, e (s v) = ν (⟨e 0, hmem⟩, WithLp.toLp 2 (σ v)) := fun v =>
      congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply _)
    have hFs : F.comp s = σ := ContinuousMap.ext fun v => by
      show c.toMap ⟨e (s v), _⟩ = σ v
      simp only [hes]
      exact tubeChart_apply hT hν h0 _ _
    have hs : MapsTo s ({0}ᶜ : Set (Fin 2 → ℝ)) B := fun v hv h => hσm hv (by
      rw [mem_singleton_iff, ← hFs]
      have h' : (⟨e (s v), hsub (mem_range_self _)⟩ : c.nhd) ∈ c.toMap ⁻¹' {0} :=
        (c.mem_zeroSet_iff _).1 (by rw [zeroSet_tubeChart]; exact (hTe _).2 h)
      exact h')
    have hid : relativeHomology.map ℤ σ (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hσm k
        = 𝟙 _ := by
      let H : C((Fin 2 → ℝ) × unitInterval, Fin 2 → ℝ) :=
        ⟨fun p => ((1 - (p.2 : ℝ)) * (δ / (1 + ‖p.1‖)) + (p.2 : ℝ)) • p.1,
          (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
            ((continuous_const (y := δ)).div ((continuous_const (y := (1 : ℝ))).add continuous_fst.norm)
              fun p => (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne')).add
            (continuous_subtype_val.comp continuous_snd)).smul continuous_fst⟩
      rw [relativeHomology.map_eq_of_homotopy ℤ (g := ContinuousMap.id (Fin 2 → ℝ)) hσm
        (mapsTo_id _) H (fun x => by simp [H, σ]) (fun x => by simp [H])
        (fun x hx t h => hx ((smul_eq_zero.1 h).resolve_left (ne_of_gt ?_))) k]
      · exact relativeHomology.map_id ℤ _ _ _ k
      · have hd : 0 < δ / (1 + ‖x‖) := by positivity
        rcases eq_or_lt_of_le t.2.1 with h1 | h1
        · rw [← h1]
          simpa using hd
        · nlinarith [mul_nonneg (sub_nonneg.2 t.2.2) hd.le]
    intro y
    refine ⟨(relativeHomology.map ℤ s (subset_univ _) (subset_univ B) (mapsTo_univ _ _) hs k).hom y,
      ?_⟩
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← relativeHomology.map_comp,
      relativeHomology.map_congr ℤ hFs (subset_univ _) (subset_univ _) _ _ (mapsTo_univ _ _) hσm k,
      hid]
    rfl
  · -- the plane is a deformation retract of the pair
    let q : C((Fin 2 → ℝ) × (Fin 2 → ℝ), Fin 2 → ℝ) := ⟨Prod.fst, continuous_fst⟩
    have hq : MapsTo q B ({0}ᶜ : Set (Fin 2 → ℝ)) := fun z hz => hz
    have hid : relativeHomology.map ℤ q (subset_univ B) (subset_univ _) (mapsTo_univ _ _) hq k ≫
        relativeHomology.map ℤ j (subset_univ _) (subset_univ B) (mapsTo_univ _ _) hj k = 𝟙 _ := by
      rw [← relativeHomology.map_comp, relativeHomology.map_eq_of_homotopy ℤ
        (g := ContinuousMap.id ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (hj.comp hq) (mapsTo_id _)
        ⟨fun p => (p.1.1, (p.2 : ℝ) • p.1.2), by fun_prop⟩ (fun x => by simp [j, q])
        (fun x => by simp) (fun x hx t => hx) k]
      exact relativeHomology.map_id ℤ _ _ _ k
    intro y
    exact ⟨(relativeHomology.map ℤ q (subset_univ B) (subset_univ _) (mapsTo_univ _ _) hq k).hom y,
      congrArg (fun φ => φ.hom y) hid⟩

omit [T2Space W] in
/-- A carried class is the image of a class carried by the surface as a space of its own. -/
theorem exists_lift_of_isSurfaceClass {S : Set W}
    {α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)} (h : IsSurfaceClass S α) :
    ∃ γ : (singularChainComplexB ℤ ↥(univ : Set S)).homology 2,
      IsSurfaceClass (univ : Set ↥(univ : Set S)) γ ∧
        (HomologicalComplex.homologyMap (singularChainMap ℤ (⟨fun x => ((x : S) : W),
          continuous_subtype_val.comp continuous_subtype_val⟩ : C(↥(univ : Set S), W))) 2).hom γ
          = α := by
  obtain ⟨γ, hγ, hsum⟩ := h.exists_sum_of_partition (κ := Unit) (fun _ => univ)
    (fun _ => isOpen_univ) (fun i j hij => absurd (Subsingleton.elim i j) hij) (iUnion_const _)
  exact ⟨γ (), hγ (), (hsum.trans (Fintype.sum_unique _)).symm⟩

/-- The class of the chart kills the classes of spaces mapped off the surface. -/
theorem localClass_tubeChart_map_eq_zero (hT : IsCompact T) (hν : IsOpenEmbedding ν)
    (h0 : ∀ t : T, ν (t, 0) = t) {X : Type} [TopologicalSpace X] (g : C(X, W))
    (hg : ∀ x, g x ∉ T) (γ : (singularChainComplexB ℤ X).homology 2) :
    ((tubeChart hT hν h0).localClass ℤ 2).hom
      ((HomologicalComplex.homologyMap (singularChainMap ℤ g) 2).hom γ) = 0 :=
  congrArg (fun φ => φ.hom γ)
    (ZeroSetChart.homologyMap_comp_localClass_eq_zero ℤ (tubeChart hT hν h0) g
      (fun x => by rw [zeroSet_tubeChart]; exact hg x) 2)

/-- The class of the chart kills the classes carried off the surface. -/
theorem localClass_tubeChart_eq_zero_of_disjoint (hT : IsCompact T) (hν : IsOpenEmbedding ν)
    (h0 : ∀ t : T, ν (t, 0) = t) {S : Set W}
    {α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)}
    (h : IsSurfaceClass S α) (hd : Disjoint S T) :
    ((tubeChart hT hν h0).localClass ℤ 2).hom α = 0 := by
  obtain ⟨γ, -, rfl⟩ := exists_lift_of_isSurfaceClass h
  exact localClass_tubeChart_map_eq_zero hT hν h0 (X := ↥(univ : Set S)) _
    (fun x => disjoint_left.1 hd (x : S).2) γ

/-- The class of the chart kills the surface itself, which is pushed off along the framing. -/
theorem localClass_tubeChart_self_eq_zero (hT : IsCompact T) (hν : IsOpenEmbedding ν)
    (h0 : ∀ t : T, ν (t, 0) = t) {α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)} (h : IsSurfaceClass T α) :
    ((tubeChart hT hν h0).localClass ℤ 2).hom α = 0 := by
  obtain ⟨γ, -, rfl⟩ := exists_lift_of_isSurfaceClass h
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hc : Continuous fun x : ↥(univ : Set T) => ((x : T), v) := by fun_prop
  let push : C(↥(univ : Set T), W) := ⟨fun x => ν (x.1, v), hν.continuous.comp hc⟩
  have hpush : ∀ x, push x ∉ T := fun x hx => by
    have he : ((⟨push x, hx⟩ : T), (0 : EuclideanSpace ℝ (Fin 2))) = (x.1, v) :=
      hν.injective (h0 ⟨push x, hx⟩)
    simpa [v] using congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) (congrArg Prod.snd he)
  have hc' : Continuous fun p : unitInterval × ↥(univ : Set T) => ((p.2 : T), (p.1 : ℝ) • v) := by
    fun_prop
  have hhom : ContinuousMap.Homotopic (⟨fun x => ((x : T) : W),
      continuous_subtype_val.comp continuous_subtype_val⟩ : C(↥(univ : Set T), W)) push :=
    ⟨{ toFun := fun p => ν (p.2.1, (p.1 : ℝ) • v)
       continuous_toFun := hν.continuous.comp hc'
       map_zero_left := fun x => by simp [h0]
       map_one_left := fun x => by simp [push] }⟩
  rw [homologyMap_singularChainMap_eq_of_homotopic ℤ hhom]
  exact localClass_tubeChart_map_eq_zero hT hν h0 push hpush γ

omit [TopologicalSpace W] [T2Space W] in
/-- A surjection sends a generator to a generator. -/
theorem span_singleton_map_eq_top {M N : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup N]
    [Module ℤ N] {f : M →ₗ[ℤ] N} (hf : Function.Surjective f) {x : M}
    (hx : Submodule.span ℤ {x} = ⊤) : Submodule.span ℤ {f x} = ⊤ := by
  rw [← image_singleton, ← Submodule.map_span, hx, Submodule.map_top, LinearMap.range_eq_top.2 hf]

/-- The chart of a point parametrised by the plane sends a generator of the local homology there
to a generator. -/
theorem span_localClass_coordChart_eq_top {X : Type} [TopologicalSpace X] [T1Space X]
    (d : C(Fin 2 → ℝ, X)) (hd : IsOpenEmbedding d) (γ : (singularChainComplexB ℤ X).homology 2)
    (hγ : Submodule.span ℤ {(ZeroSetChart.toRelative ℤ ({d 0}ᶜ : Set X) 2).hom γ} = ⊤) :
    Submodule.span ℤ {((ZeroSetChart.coordChart d hd).localClass ℤ 2).hom γ} = ⊤ := by
  set c := ZeroSetChart.coordChart d hd
  have hz : c.zeroSet = {d 0} := ZeroSetChart.zeroSet_coordChart d hd
  rw [← hz] at hγ
  have := c.isIso_map_incl ℤ 2
  have hiso : IsIso (relativeHomology.map ℤ c.toMap (subset_univ c.puncturedNhd)
      (subset_univ _) (mapsTo_univ c.toMap univ) c.mapsTo_toMap 2) :=
    relativeHomology.isIso_map_of_isOpenEmbedding ℤ c.toMap
      hd.isEmbedding.toHomeomorph.symm.isOpenEmbedding isClosed_singleton
      (fun x _ => hd.isEmbedding.toHomeomorph.symm.surjective x)
      (Set.ext fun y => not_congr (c.mem_zeroSet_iff y.2)) c.mapsTo_toMap 2
  let K := (asIso (inv (relativeHomology.map ℤ c.incl (subset_univ c.puncturedNhd)
    (subset_univ c.zeroSetᶜ) (mapsTo_univ c.incl univ) c.mapsTo_incl 2) ≫
    relativeHomology.map ℤ c.toMap (subset_univ c.puncturedNhd)
      (subset_univ _) (mapsTo_univ c.toMap univ) c.mapsTo_toMap 2)).toLinearEquiv
  have h2 : Submodule.map K.toLinearMap (Submodule.span ℤ
      {(ZeroSetChart.toRelative ℤ c.zeroSetᶜ 2).hom γ}) = ⊤ := by
    rw [hγ, Submodule.map_top, LinearEquiv.range]
  rw [Submodule.map_span, image_singleton] at h2
  exact h2

/-- The class of the chart generates on a connected surface meeting the core once transversely. -/
theorem span_localClass_tubeChart_eq_top (hT : IsCompact T) (hν : IsOpenEmbedding ν)
    (h0 : ∀ t : T, ν (t, 0) = t) {S : Set W}
    {α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)}
    (h : IsSurfaceClass S α) (hconn : IsConnected S) (hm : MeetOnceTransversely S T) :
    Submodule.span ℤ {((tubeChart hT hν h0).localClass ℤ 2).hom α} = ⊤ := by
  obtain ⟨p, hp, hcoord⟩ := exists_transverse_coordinates hm
  have hpm : p ∈ S ∩ T := hp ▸ rfl
  obtain ⟨e, he, hsub, hep, heST⟩ := hcoord (range ν) hν.isOpen_range
    ⟨(⟨p, hpm.2⟩, 0), h0 ⟨p, hpm.2⟩⟩
  obtain ⟨γ, hγ, rfl⟩ := exists_lift_of_isSurfaceClass h
  have hS : ConnectedSpace S := isConnected_iff_connectedSpace.1 hconn
  have : ConnectedSpace ↥(univ : Set S) :=
    (Homeomorph.Set.univ S).symm.surjective.connectedSpace (Homeomorph.Set.univ S).symm.continuous
  let ι : C(↥(univ : Set S), W) := ⟨fun x => ((x : S) : W),
    continuous_subtype_val.comp continuous_subtype_val⟩
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hpair : Continuous fun a : Fin 2 → ℝ => (a, (0 : Fin 2 → ℝ)) := by fun_prop
  -- the coordinates of the surface at the meeting point
  let d : C(Fin 2 → ℝ, ↥(univ : Set S)) :=
    ⟨fun a => ⟨⟨e (a, 0), (heST _).1.2 rfl⟩, mem_univ _⟩,
      ((e.continuous.comp hpair).subtype_mk _).subtype_mk _⟩
  have hd : IsOpenEmbedding d := by
    refine ⟨IsEmbedding.of_comp d.continuous ι.continuous
      (he.isEmbedding.comp (isEmbedding_prodMkLeft 0)), ?_⟩
    convert he.isOpen_range.preimage ι.continuous using 1
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨(a, 0), rfl⟩
    · rintro ⟨z, hz⟩
      refine ⟨z.1, hι.injective ?_⟩
      show e (z.1, 0) = ι x
      rw [← hz, ← (heST z).1.1 (hz ▸ (x : S).2)]
  let g : C(Fin 2 → ℝ, Fin 2 → ℝ) :=
    ⟨fun a => (tubeChart hT hν h0).toMap ⟨e (a, 0), hsub (mem_range_self _)⟩,
      (tubeChart hT hν h0).toMap.continuous.comp ((e.continuous.comp hpair).subtype_mk _)⟩
  have hgm : MapsTo g ({0}ᶜ : Set (Fin 2 → ℝ)) {0}ᶜ := fun a ha hga => ha ((heST (a, 0)).2.1 (by
    rw [← zeroSet_tubeChart hT hν h0]
    exact ⟨⟨e (a, 0), hsub (mem_range_self _)⟩, hga, rfl⟩))
  have hg0 : g 0 = 0 := by
    refine ((tubeChart hT hν h0).mem_zeroSet_iff _).1 ?_
    rw [zeroSet_tubeChart]
    exact (heST _).2.2 rfl
  let d₀ := ZeroSetChart.coordChart d hd
  let c' : ZeroSetChart ↥(univ : Set S) (Fin 2 → ℝ) :=
    { nhd := range d
      isOpen_nhd := hd.isOpen_range
      toMap := g.comp d₀.toMap
      isClosed_zeroSet := by
        convert (isClosed_singleton : IsClosed ({d 0} : Set ↥(univ : Set S))) using 1
        rw [← ZeroSetChart.zeroSet_coordChart d hd]
        refine Set.ext fun x => ⟨?_, ?_⟩ <;> rintro ⟨y, hy, rfl⟩ <;> refine ⟨y, ?_, rfl⟩
        · by_contra h'
          exact hgm h' hy
        · exact (congrArg g hy).trans hg0 }
  have hc' : HomologicalComplex.homologyMap (singularChainMap ℤ ι) 2 ≫
      (tubeChart hT hν h0).localClass ℤ 2 = c'.localClass ℤ 2 := by
    refine (tubeChart hT hν h0).localClass_comp_map ℤ c' ι ?_ ?_ ?_ 2
    · rintro _ ⟨a, rfl⟩
      exact hsub (mem_range_self _)
    · rintro ⟨_, a, rfl⟩
      exact congrArg g (ZeroSetChart.coordChart_toMap_apply d hd a (mem_range_self a))
    · intro x hx
      rw [mem_preimage, zeroSet_tubeChart] at hx
      have hxp : ι x ∈ ({p} : Set W) := hp ▸ ⟨(x : S).2, hx⟩
      exact ⟨0, hι.injective (hep.trans (mem_singleton_iff.1 hxp).symm)⟩
  have hsurj := surjective_map_toMap_comp_transverse hT hν h0 e he hsub
    (hep.symm ▸ hpm.2) (fun z => (heST z).2) g (fun a => rfl) hgm 2
  have hgen := span_localClass_coordChart_eq_top d hd γ (hγ.span_toRelative_eq_top (d 0))
  show Submodule.span ℤ {(HomologicalComplex.homologyMap (singularChainMap ℤ ι) 2 ≫
    (tubeChart hT hν h0).localClass ℤ 2).hom γ} = ⊤
  rw [hc', d₀.localClass_postcomp ℤ g hgm c' rfl (fun y => rfl) hg0 2, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  exact span_singleton_map_eq_top hsurj hgen

/-- **The intersection with a framed surface.**  A homomorphism on the second homology that
kills what lives off the surface and the surface itself, and is `±1` on every connected surface
meeting it once transversely. -/
theorem exists_intersectionFunctional (hT : IsCompact T) (hν : IsOpenEmbedding ν)
    (h0 : ∀ t : T, ν (t, 0) = t) :
    ∃ ψ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) →+ ℤ,
      (∀ S α, IsSurfaceClass S α → Disjoint S T → ψ α = 0) ∧
      (∀ α, IsSurfaceClass T α → ψ α = 0) ∧
      ∀ S α, IsSurfaceClass S α → IsConnected S → MeetOnceTransversely S T →
        ψ α = 1 ∨ ψ α = -1 := by
  obtain ⟨L⟩ := relativeHomology.nonempty_linearEquiv_pi_compl_zero (R := ℤ) 2
  let φ : (singularChainComplexB ℤ W).homology 2 →ₗ[ℤ] ℤ :=
    L.symm.toLinearMap.comp ((tubeChart hT hν h0).localClass ℤ 2).hom
  refine ⟨φ.toAddMonoidHom, fun S α h hd => ?_, fun α h => ?_, fun S α h hconn hm => ?_⟩
  · exact (congrArg L.symm (localClass_tubeChart_eq_zero_of_disjoint hT hν h0 h hd)).trans
      L.symm.map_zero
  · exact (congrArg L.symm (localClass_tubeChart_self_eq_zero hT hν h0 h)).trans L.symm.map_zero
  · have hu := span_singleton_map_eq_top (f := L.symm.toLinearMap) L.symm.surjective
      (span_localClass_tubeChart_eq_top hT hν h0 h hconn hm)
    exact Int.isUnit_iff.1 (Ideal.span_singleton_eq_top.1 hu)

end TopManifold

end
