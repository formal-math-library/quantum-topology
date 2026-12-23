import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.RankTwo
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.BraidingSeries
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.SeriesMap
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.HighestWeight
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Braiding
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The braided category of weight representations

Over a domain in which the parameter is no root of unity a canonical series and a symmetric
bicharacter extending the parameter make the weight representations of a root datum of finite type
a braided category, whose braidings are R-matrix braidings. A morphism out of a tensor product is
fixed by its values where the first factor is killed by every `E i`, and where the second is killed
by every `F i`, because over the field of fractions such vectors generate; this gives the
hexagons.

## Main definitions

* `Canon.WeightRepresentation.exchanged`: the representation with the roles of `E i` and `F i`
  exchanged.

## Main results

* `Canon.WeightRepresentation.exists_braidedCategory_of_isFlip`
* `Canon.WeightRepresentation.exists_braidedCategory`
-/

noncomputable section

open Finsupp TensorProduct
open CategoryTheory MonoidalCategory

namespace Canon.WeightRepresentation

open RootDatum.TriangularModel

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ}

/-- The weight representation with `E i` and `F i` exchanged and the weights negated. -/
def exchanged (V : WeightRepresentation R q) : WeightRepresentation R q where
  space := V.space
  weightSpace μ := V.weightSpace (-μ)
  weightSpace_indep := V.weightSpace_indep.comp neg_injective
  iSup_weightSpace := le_antisymm le_top (V.iSup_weightSpace.ge.trans
    (iSup_le fun μ => le_iSup_of_le (-μ) (by rw [neg_neg])))
  E := V.F
  F := V.E
  E_mem i μ v hv := by
    rw [neg_add, ← sub_eq_add_neg]
    exact V.F_mem i _ v hv
  F_mem i μ v hv := by
    rw [neg_sub, sub_eq_add_neg, add_comm]
    exact V.E_mem i _ v hv
  E_F_self i μ v hv := by
    rw [← neg_sub, V.E_F_self i _ v hv, map_neg, qInt_neg, neg_smul, neg_neg]
  E_F_ne i j h := (V.E_F_ne j i h.symm).symm
  serre_E := V.serre_F
  serre_F := V.serre_E

/-- The exchanged representation swaps `K i⁻¹` with `K i`. -/
lemma exchanged_Kinv (V : WeightRepresentation R q) (i : I) : V.exchanged.Kinv i = V.K i :=
  V.exchanged.ext_weight fun μ (v : V.space) (hv : v ∈ V.weightSpace (-μ)) => by
    rw [V.exchanged.Kinv_apply (v := v) i hv]
    refine Eq.trans ?_ (V.K_apply i hv).symm
    rw [KValue_neg]
    rfl

variable [IsDomain S] (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hD hq

/-- A family of linear maps out of a weight representation, stable under composition with the
`F i` up to `K i⁻¹`, vanishes when it vanishes on the weight vectors killed by every `E i`. -/
theorem eq_zero_of_forall_singular (U : WeightRepresentation R q) {ι : Type*} {M : Type u}
    [AddCommGroup M] [Module S M] [Module.Free S M] (G : ι → U.space →ₗ[S] M)
    (hstep : ∀ i y, ∃ (y' : ι) (A : Module.End S M),
      G y ∘ₗ U.F i = A ∘ₗ G y - G y' ∘ₗ U.Kinv i)
    (h : ∀ μ, ∀ u ∈ U.weightSpace μ, (∀ i, U.E i u = 0) → ∀ y, G y u = 0) (y : ι) : G y = 0 := by
  classical
  let K := FractionRing S
  have hqK := baseParameter_pow_ne_one (K := K) hq (IsFractionRing.injective S K)
  have hinjM : Function.Injective fun m : M => (1 : K) ⊗ₜ[S] m := by
    intro x z e
    let b := Module.Free.chooseBasis S M
    have h' := congrArg (Algebra.TensorProduct.basis K b).repr e
    simp only [Algebra.TensorProduct.basis_repr_tmul, one_smul] at h'
    exact b.repr.injective
      (Finsupp.mapRange_injective _ (map_zero _) (IsFractionRing.injective S K) h')
  have hden : ∀ ξ : K ⊗[S] U.space, ∃ r : S, r ≠ 0 ∧ ∃ u, algebraMap S K r • ξ = 1 ⊗ₜ u := by
    intro ξ
    induction ξ using TensorProduct.induction_on with
    | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
    | tmul t u =>
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) t
      refine ⟨b, nonZeroDivisors.ne_zero hb, a • u, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_div_cancel₀ _
        (by simpa using nonZeroDivisors.ne_zero hb), TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    | add a b ha hb =>
      obtain ⟨r, hr, u, hu⟩ := ha
      obtain ⟨r', hr', u', hu'⟩ := hb
      refine ⟨r * r', mul_ne_zero hr hr', r' • u + r • u', ?_⟩
      rw [smul_add, TensorProduct.tmul_add, map_mul, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul, ← hu, ← hu', ← algebraMap_smul K r', ← algebraMap_smul K r,
        smul_smul, smul_smul, mul_comm (algebraMap S K r')]
  have key : ∀ (g : (U.baseChange K).HighestVector) (a : List I) (y : ι),
      (G y).baseChange K (g.wordVector a) = 0 := by
    intro g a
    induction a with
    | nil =>
      intro y
      obtain ⟨r, hr, u, hu⟩ := hden g.vec
      have hu' : (1 : K) ⊗ₜ[S] U.weightProj g.weight u = algebraMap S K r • g.vec := by
        rw [← LinearMap.baseChange_tmul, ← hu, map_smul,
          U.baseChange_weightProj K g.mem, if_pos rfl]
      have hsing : ∀ i, U.E i (U.weightProj g.weight u) = 0 := fun i =>
        tmul_one_injective (K := K) (V := U) (by
          change (1 : K) ⊗ₜ[S] U.E i (U.weightProj g.weight u) = 1 ⊗ₜ 0
          rw [TensorProduct.tmul_zero, ← LinearMap.baseChange_tmul, hu', map_smul,
            show (U.E i).baseChange K g.vec = 0 from g.E_eq_zero i, smul_zero])
      have e : (G y).baseChange K (algebraMap S K r • g.vec) = 0 := by
        rw [← hu', LinearMap.baseChange_tmul,
          h _ _ (U.weightProj_mem _ u) hsing y, TensorProduct.tmul_zero]
      rw [map_smul, smul_eq_zero] at e
      exact e.resolve_left ((map_ne_zero_iff _ (IsFractionRing.injective S K)).2 hr)
    | cons i a ih =>
      intro y
      obtain ⟨y', A, hA⟩ := hstep i y
      have e := LinearMap.congr_fun (congrArg (LinearMap.baseChange K) hA) (g.wordVector a)
      rw [LinearMap.baseChange_comp, LinearMap.baseChange_sub, LinearMap.baseChange_comp,
        LinearMap.baseChange_comp, ← Kinv_baseChange] at e
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply] at e
      change (G y).baseChange K ((U.F i).baseChange K (g.wordVector a)) = 0
      rw [e, ih y, map_zero, (U.baseChange K).Kinv_apply i (g.wordVector_mem a), map_smul, ih y',
        smul_zero, sub_zero]
  obtain ⟨n, g, p, hp⟩ := exists_sum_eq_id hD hqK (U.baseChange K)
  refine LinearMap.ext fun u => hinjM ?_
  simp only [LinearMap.zero_apply, TensorProduct.tmul_zero]
  rw [← LinearMap.baseChange_tmul]
  have hzero : ∀ k (x : (g k).rep.space), (G y).baseChange K (x : (U.baseChange K).space) = 0 :=
    fun k x => (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact key (g k) a y) :
      (g k).wordSpan ≤ LinearMap.ker ((G y).baseChange K)) x.2
  conv_lhs => rw [← LinearMap.id_apply (R := K) ((1 : K) ⊗ₜ[S] u)]
  have e := LinearMap.congr_fun (congrArg Hom.toLinearMap hp) ((1 : K) ⊗ₜ[S] u)
  rw [id_toLinearMap] at e
  rw [← e, show (∑ k, p k ≫ (g k).generated.incl).toLinearMap =
      ∑ k, (p k ≫ (g k).generated.incl).toLinearMap from
        map_sum (AddMonoidHom.mk' (fun f : U.baseChange K ⟶ U.baseChange K => f.toLinearMap)
          fun _ _ => rfl) _ _, LinearMap.sum_apply, map_sum]
  exact Finset.sum_eq_zero fun k _ => by
    rw [comp_toLinearMap, LinearMap.comp_apply]
    exact hzero k _

/-- Morphisms out of a tensor product agree when they agree where the first factor is killed by
every `E i`. -/
theorem hom_ext_singular {U Y T : WeightRepresentation R q} {f g : tensor U Y ⟶ T}
    (h : ∀ μ, ∀ u ∈ U.weightSpace μ, (∀ i, U.E i u = 0) → ∀ ν, ∀ y ∈ Y.weightSpace ν,
      f.toLinearMap (u ⊗ₜ[S] y) = g.toLinearMap (u ⊗ₜ[S] y)) : f = g := by
  let G : Y.space → U.space →ₗ[S] T.space := fun y =>
    (f.toLinearMap - g.toLinearMap) ∘ₗ (TensorProduct.mk S U.space Y.space).flip y
  have hG : ∀ y, G y = 0 := by
    refine eq_zero_of_forall_singular hD hq U G
      (fun i y => ⟨Y.F i y, T.F i, LinearMap.ext fun u => ?_⟩)
      fun μ u hu hE y => ?_
    · have e₁ := f.comm_F i (u ⊗ₜ[S] y)
      have e₂ := g.comm_F i (u ⊗ₜ[S] y)
      rw [show (tensor U Y).F i (u ⊗ₜ[S] y) = U.tensorF Y i (u ⊗ₜ y) from rfl, tensorF_tmul,
        map_add] at e₁ e₂
      simp only [G, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, map_sub, ← e₁, ← e₂]
      abel
    · have := LinearMap.congr_fun (Y.ext_weight (f := f.toLinearMap ∘ₗ TensorProduct.mk S _ _ u)
        (g := g.toLinearMap ∘ₗ TensorProduct.mk S _ _ u) fun ν z hz => h μ u hu hE ν z hz) y
      simpa [G, sub_eq_zero] using this
  exact hom_ext (TensorProduct.ext' fun u y => sub_eq_zero.1 (LinearMap.congr_fun (hG y) u))

/-- Morphisms out of a tensor product agree when they agree where the second factor is killed by
every `F i`. -/
theorem hom_ext_cosingular {Y W T : WeightRepresentation R q} {f g : tensor Y W ⟶ T}
    (h : ∀ ν, ∀ w ∈ W.weightSpace ν, (∀ i, W.F i w = 0) → ∀ μ, ∀ y ∈ Y.weightSpace μ,
      f.toLinearMap (y ⊗ₜ[S] w) = g.toLinearMap (y ⊗ₜ[S] w)) : f = g := by
  let G : Y.space → W.exchanged.space →ₗ[S] T.space := fun y =>
    (f.toLinearMap - g.toLinearMap) ∘ₗ TensorProduct.mk S Y.space W.space y
  have hG : ∀ y, G y = 0 := by
    refine eq_zero_of_forall_singular hD hq W.exchanged G
      (fun i y => ⟨Y.E i y, T.E i, LinearMap.ext fun (w : W.space) => ?_⟩)
      fun μ (w : W.space) hw hE y => ?_
    · have e₁ := f.comm_E i (y ⊗ₜ[S] w)
      have e₂ := g.comm_E i (y ⊗ₜ[S] w)
      rw [show (tensor Y W).E i (y ⊗ₜ[S] w) = Y.tensorE W i (y ⊗ₜ w) from rfl, tensorE_tmul,
        map_add] at e₁ e₂
      rw [exchanged_Kinv]
      change (f.toLinearMap - g.toLinearMap) (y ⊗ₜ[S] W.E i w) =
        T.E i ((f.toLinearMap - g.toLinearMap) (y ⊗ₜ[S] w)) -
          (f.toLinearMap - g.toLinearMap) (Y.E i y ⊗ₜ[S] W.K i w)
      simp only [LinearMap.sub_apply, map_sub, ← e₁, ← e₂]
      abel
    · have := LinearMap.congr_fun (Y.ext_weight
        (f := f.toLinearMap ∘ₗ (TensorProduct.mk S _ _).flip (w : W.space))
        (g := g.toLinearMap ∘ₗ (TensorProduct.mk S _ _).flip (w : W.space))
        fun ν z hz => h _ w hw hE ν z hz) y
      change (f.toLinearMap - g.toLinearMap) (y ⊗ₜ[S] w) = 0
      simpa [sub_eq_zero] using this
  exact hom_ext (TensorProduct.ext' fun y w => sub_eq_zero.1 (LinearMap.congr_fun (hG y) w))

/-- `c` is the flip times `κ` where every `E i` kills the first factor. -/
def IsFlipOnSingular (κ : X → X → Sˣ) {V W : WeightRepresentation R q}
    (c : tensor V W ⟶ tensor W V) : Prop :=
  ∀ μ ν, ∀ v ∈ V.weightSpace μ, (∀ i, V.E i v = 0) → ∀ w ∈ W.weightSpace ν,
    c.toLinearMap (v ⊗ₜ w) = (κ μ ν : S) • (w ⊗ₜ[S] v)

/-- `c` is the flip times `κ` where every `F i` kills the second factor. -/
def IsFlipOnCosingular (κ : X → X → Sˣ) {V W : WeightRepresentation R q}
    (c : tensor V W ⟶ tensor W V) : Prop :=
  ∀ μ ν, ∀ v ∈ V.weightSpace μ, ∀ w ∈ W.weightSpace ν, (∀ i, W.F i w = 0) →
    c.toLinearMap (v ⊗ₜ w) = (κ μ ν : S) • (w ⊗ₜ[S] v)

variable {κ : X → X → Sˣ}

/-- All standard series with the same Cartan part have the same series maps, so the series map of
one of them is the R-matrix braiding. -/
theorem isRMatrixBraiding_of_series (hadd : ∀ μ μ' ν, κ (μ + μ') ν = κ μ ν * κ μ' ν)
    (hsymm : ∀ μ ν, κ μ ν = κ ν μ) (hroot : ∀ i μ, κ (R.root i) μ = KValue R q i μ)
    {θ : List I → List I →₀ S} (hθ : IsStandardSeries R q κ θ) {V W : WeightRepresentation R q}
    {c : tensor V W ⟶ tensor W V} (hc : IsSeriesMap κ θ c) : IsRMatrixBraiding κ c :=
  ⟨hadd, hsymm, hroot, ⟨θ, hθ⟩, fun θ' hθ' => by
    obtain ⟨b, hb⟩ := hθ'.2.2.1
    rw [show c = (b.braiding V W).hom from hom_ext_singular hD hq fun μ x hx hE ν y hy =>
      (hc.apply_singular hθ.1 hx hE hy).trans ((hb V W).apply_singular hθ'.1 hx hE hy).symm]
    exact hb V W⟩

/-- Maps that are flips on singular vectors are natural. -/
lemma tensorHom_comp_of_isFlipOnSingular {V V' W W' : WeightRepresentation R q} (f : V ⟶ V')
    (g : W ⟶ W') {c : tensor V W ⟶ tensor W V} {c' : tensor V' W' ⟶ tensor W' V'}
    (hc : IsFlipOnSingular κ c) (hc' : IsFlipOnSingular κ c') :
    tensorHom f g ≫ c' = c ≫ tensorHom g f := by
  refine hom_ext_singular hD hq fun μ v hv hE ν w hw => ?_
  change c'.toLinearMap (f.toLinearMap v ⊗ₜ[S] g.toLinearMap w) =
    TensorProduct.map g.toLinearMap f.toLinearMap (c.toLinearMap (v ⊗ₜ w))
  rw [hc μ ν v hv hE w hw, hc' μ ν _ (f.map_mem μ v hv)
    (fun i => by rw [← f.comm_E, hE i, map_zero]) _ (g.map_mem ν w hw), map_smul,
    TensorProduct.map_tmul]

variable (hκ : ∀ μ μ' ν, κ (μ + μ') ν = κ μ ν * κ μ' ν) (hsymm : ∀ μ ν, κ μ ν = κ ν μ)

include hκ hsymm in
/-- Maps that are flips on singular vectors satisfy the first hexagon identity. -/
lemma hexagon_forward_of_isFlipOnSingular {U V W : WeightRepresentation R q}
    {c : tensor U (tensor V W) ⟶ tensor (tensor V W) U} {c₁ : tensor U V ⟶ tensor V U}
    {c₂ : tensor U W ⟶ tensor W U} (hc : IsFlipOnSingular κ c) (hc₁ : IsFlipOnSingular κ c₁)
    (hc₂ : IsFlipOnSingular κ c₂) :
    (associator U V W).hom ≫ c ≫ (associator V W U).hom =
      tensorHom c₁ (𝟙 W) ≫ (associator V U W).hom ≫ tensorHom (𝟙 V) c₂ := by
  rw [← cancel_epi (associator U V W).inv, Iso.inv_hom_id_assoc]
  refine hom_ext_singular hD hq fun μ u hu hE l x hx => ?_
  let L : tensor U (tensor V W) ⟶ tensor V (tensor W U) :=
    c ≫ (associator V W U).hom
  let L' : tensor U (tensor V W) ⟶ tensor V (tensor W U) :=
    (associator U V W).inv ≫ tensorHom (c₁) (𝟙 W) ≫
      (associator V U W).hom ≫ tensorHom (𝟙 V) (c₂)
  refine V.tensorWeightSpace_le W
    (N := LinearMap.eqLocus (L.toLinearMap ∘ₗ TensorProduct.mk S _ _ u)
      (L'.toLinearMap ∘ₗ TensorProduct.mk S _ _ u)) (fun m n h v hv w hw => ?_) hx
  change (TensorProduct.assoc S V.space W.space U.space)
      ((c).toLinearMap (u ⊗ₜ (v ⊗ₜ w))) =
    TensorProduct.map LinearMap.id (c₂).toLinearMap
      ((TensorProduct.assoc S V.space U.space W.space)
        ((c₁).toLinearMap (u ⊗ₜ v) ⊗ₜ w))
  rw [hc _ _ u hu hE _ (V.tmul_mem_tensorWeightSpace W hv hw), hc₁ _ _ u hu hE v hv]
  simp only [← TensorProduct.smul_tmul', map_smul, TensorProduct.assoc_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply,
    hc₂ _ _ u hu hE w hw, TensorProduct.tmul_smul,
    smul_smul]
  rw [hsymm μ (m + n), hκ, hsymm m, hsymm n, Units.val_mul]

include hκ in
/-- Maps that are flips on cosingular vectors satisfy the second hexagon identity. -/
lemma hexagon_reverse_of_isFlipOnCosingular {U V W : WeightRepresentation R q}
    {c : tensor (tensor U V) W ⟶ tensor W (tensor U V)} {c₁ : tensor V W ⟶ tensor W V}
    {c₂ : tensor U W ⟶ tensor W U} (hc : IsFlipOnCosingular κ c) (hc₁ : IsFlipOnCosingular κ c₁)
    (hc₂ : IsFlipOnCosingular κ c₂) :
    (associator U V W).inv ≫ c ≫ (associator W U V).inv =
      tensorHom (𝟙 U) c₁ ≫ (associator U W V).inv ≫ tensorHom c₂ (𝟙 V) := by
  rw [← cancel_epi (associator U V W).hom, Iso.hom_inv_id_assoc]
  refine hom_ext_cosingular hD hq fun ν w hw hF l x hx => ?_
  let L : tensor (tensor U V) W ⟶ tensor (tensor W U) V :=
    c ≫ (associator W U V).inv
  let L' : tensor (tensor U V) W ⟶ tensor (tensor W U) V :=
    (associator U V W).hom ≫ tensorHom (𝟙 U) (c₁) ≫
      (associator U W V).inv ≫ tensorHom (c₂) (𝟙 V)
  refine U.tensorWeightSpace_le V
    (N := LinearMap.eqLocus (L.toLinearMap ∘ₗ (TensorProduct.mk S _ _).flip w)
      (L'.toLinearMap ∘ₗ (TensorProduct.mk S _ _).flip w)) (fun m n h u hu v hv => ?_) hx
  change (TensorProduct.assoc S W.space U.space V.space).symm
      ((c).toLinearMap ((u ⊗ₜ v) ⊗ₜ w)) =
    TensorProduct.map (c₂).toLinearMap LinearMap.id
      ((TensorProduct.assoc S U.space W.space V.space).symm
        (u ⊗ₜ (c₁).toLinearMap (v ⊗ₜ w)))
  rw [hc _ _ _ (U.tmul_mem_tensorWeightSpace V hu hv) w hw hF, hc₁ _ _ v hv w hw hF]
  simp only [TensorProduct.tmul_smul, map_smul, TensorProduct.assoc_symm_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply,
    hc₂ _ _ u hu w hw hF,
    ← TensorProduct.smul_tmul', smul_smul]
  rw [hκ, Units.val_mul, mul_comm]

include hκ hsymm in
/-- A monoidal class of weight representations with isomorphisms that are flips times a symmetric
bicharacter on singular and on cosingular vectors is braided by them. -/
theorem exists_braidedCategory_of_isFlip (P : ObjectProperty (WeightRepresentation R q))
    [P.IsMonoidal] (c : ∀ V W : P.FullSubcategory, tensor V.obj W.obj ≅ tensor W.obj V.obj)
    (hs : ∀ V W, IsFlipOnSingular κ (c V W).hom) (hc : ∀ V W, IsFlipOnCosingular κ (c V W).hom) :
    ∃ b : BraidedCategory P.FullSubcategory,
      ∀ V W, (b.braiding V W).hom.hom = (c V W).hom := by
  refine ⟨
    { braiding := fun V W => ObjectProperty.isoMk _ (c V W)
      braiding_naturality_right := fun U V W f => ObjectProperty.hom_ext _
        (tensorHom_comp_of_isFlipOnSingular hD hq (𝟙 U.obj) f.hom (hs U V) (hs U W))
      braiding_naturality_left := fun f W => ObjectProperty.hom_ext _
        (tensorHom_comp_of_isFlipOnSingular hD hq f.hom (𝟙 W.obj) (hs _ W) (hs _ W))
      hexagon_forward := fun U V W => ObjectProperty.hom_ext _
        (hexagon_forward_of_isFlipOnSingular hD hq hκ hsymm (hs U (V ⊗ W)) (hs U V) (hs U W))
      hexagon_reverse := fun U V W => ObjectProperty.hom_ext _
        (hexagon_reverse_of_isFlipOnCosingular hD hq hκ (hc (U ⊗ V) W) (hc V W) (hc U W)) },
    fun V W => rfl⟩

omit hD
variable (hinj : Function.Injective R.rootHom) {θ : List I → List I →₀ S}
  (hθ : D.IsCanonicalSeries q θ)
  (hroot : ∀ i μ, κ (R.root i) μ = KValue R q i μ)

include hinj hθ hκ hsymm hroot

/-- The braiding as an isomorphism. -/
def braidingIso (V W : WeightRepresentation R q) : tensor V W ≅ tensor W V :=
  let c := V.braidingHom W hκ hsymm hroot hq hinj hθ
  let e : (tensor V W).space ≃ₗ[S] (tensor W V).space :=
    LinearEquiv.ofBijective c.toLinearMap (V.bijective_braidingHom W hκ hsymm hroot hq hinj hθ)
  isoOfLinearEquiv e c.map_mem
    (fun μ w hw => by
      have h := map_weightProj e.toLinearMap c.map_mem μ (e.symm w)
      rw [LinearEquiv.coe_coe, e.apply_symm_apply, (tensor W V).weightProj_self hw] at h
      rw [← (e.symm_apply_eq.2 h.symm).symm]
      exact (tensor V W).weightProj_mem μ _)
    c.comm_E c.comm_F

/-- The isomorphism underlying the braiding is the braiding map. -/
lemma braidingIso_hom (V W : WeightRepresentation R q) :
    (braidingIso hq hκ hsymm hinj hθ hroot V W).hom =
      V.braidingHom W hκ hsymm hroot hq hinj hθ :=
  hom_ext rfl

/-- The braiding is the flip times `κ` on singular vectors. -/
lemma isFlipOnSingular_braidingHom (V W : WeightRepresentation R q) :
    IsFlipOnSingular κ (V.braidingHom W hκ hsymm hroot hq hinj hθ) :=
  fun _ _ _ hv hE _ hw => V.braidingHom_apply_singular W hκ hsymm hroot hq hinj hθ hv hE hw

/-- The braiding is the flip times `κ` on cosingular vectors. -/
lemma isFlipOnCosingular_braidingHom (V W : WeightRepresentation R q) :
    IsFlipOnCosingular κ (V.braidingHom W hκ hsymm hroot hq hinj hθ) :=
  fun _ _ _ hv _ hw hF => V.braidingHom_apply_cosingular W hκ hsymm hroot hq hinj hθ hv hw hF

include hD

omit hD hinj hκ hsymm hroot in
/-- The coefficients of a canonical series on the powers of one generator. -/
theorem qFactorial_mul_series_replicate (i : I) (n : ℕ) :
    qFactorial (q ^ D.d i) n * θ (List.replicate n i) (List.replicate n i) =
      (((q ^ D.d i) ^ (n * (n - 1) / 2) : Sˣ) : S) *
        (((q ^ D.d i : Sˣ) : S) - (((q ^ D.d i)⁻¹ : Sˣ) : S)) ^ n := by
  classical
  set x := List.replicate n i with hx
  set p := D.wordPairing q x x with hp
  have h := hθ.sum_pairing x x (List.Perm.refl _)
  have hperms : x.permutations.toFinset = {x} := Finset.ext fun a => by
    simp only [List.mem_toFinset, List.mem_permutations, Finset.mem_singleton, hx,
      List.perm_replicate]
  have hsupp : (θ x).support ⊆ {x} := fun b hb => by
    simpa [hx, List.replicate_perm, eq_comm] using hθ.perm x b hb
  rw [hperms, Finset.sum_singleton, Finsupp.sum_of_support_subset _ hsupp _ (fun b _ => by simp),
    Finset.sum_singleton, show x.reverse = x by simp [hx], ← hp] at h
  have hexp : (((q ^ D.seriesExponent (Pos.wordDegree x) : Sˣ)) : S) =
      (((q ^ D.d i) ^ (n * (n - 1) / 2) : Sˣ) : S) *
        (((q ^ D.d i) ^ (n * (n - 1) / 2) : Sˣ) : S) := by
    have hdeg : Pos.wordDegree x = single i (n : ℤ) := by
      rw [hx]
      clear h hp p hperms hsupp hx x
      induction n with
      | zero => simp
      | succ m ih => rw [List.replicate_succ, Pos.wordDegree_cons, ih, Nat.cast_succ,
          add_comm (m : ℤ), single_add]
    rw [← Units.val_mul, ← pow_add, ← pow_mul, ← zpow_natCast q (D.d i * _), hdeg,
      CartanDatum.seriesExponent]
    congr 2
    rw [Finsupp.sum_single_index (mul_zero _), D.form_single, CartanDatum.dot_self]
    obtain ⟨m, hm⟩ : ∃ m, n * (n - 1) = 2 * m := by
      rcases n with _ | n
      · exact ⟨0, rfl⟩
      · obtain ⟨m, hm⟩ := Nat.even_mul_succ_self n
        exact ⟨m, by rw [Nat.add_sub_cancel, mul_comm, hm, two_mul]⟩
    rw [hm, Nat.mul_div_cancel_left _ two_pos]
    have hm' : (n : ℤ) * ((n : ℤ) - 1) = 2 * m := by
      rcases n with _ | n
      · simpa using hm
      · have := congrArg (Nat.cast : ℕ → ℤ) hm
        push_cast at this ⊢
        simpa using this
    rw [show (n : ℤ) * ((n : ℤ) * (2 * (D.d i : ℤ))) - 2 * ((D.d i : ℤ) * n) =
        2 * ((D.d i : ℤ) * (2 * m)) by rw [← hm']; ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    push_cast
    ring
  have hpne : p ≠ 0 := by
    let K := FractionRing S
    have hqK := baseParameter_pow_ne_one (K := K) hq (IsFractionRing.injective S K)
    rw [hp, hx, CartanDatum.wordPairing_replicate]
    refine mul_ne_zero (Units.ne_zero _) fun e =>
      QuantumGroup.qFactorial_qi_ne_zero (D := D) hqK i n
      ?_
    rw [← map_pow, ← map_qFactorial, e, map_zero]
  refine mul_left_cancel₀ (mul_ne_zero hpne (Units.ne_zero ((q ^ D.d i) ^ (n * (n - 1) / 2)))) ?_
  rw [CartanDatum.wordScalar, hexp, hx, List.map_replicate, List.prod_replicate] at h
  rw [← mul_assoc, mul_assoc p, ← CartanDatum.wordPairing_replicate (D := D) (q := q) i n, ← hx,
    ← hp]
  linear_combination h

include hκ in
/-- Weight representations of a root datum of finite type over a domain in which the parameter is
no root of unity are braided by the R-matrix, given a canonical series and the Cartan part. -/
theorem exists_braidedCategory :
    ∃ b : BraidedCategory (WeightRepresentation R q),
      ∀ V W, IsRMatrixBraiding κ (b.braiding V W).hom := by
  suffices h : ∃ b : BraidedCategory (WeightRepresentation R q),
      ∀ V W, IsSeriesMap κ θ (b.braiding V W).hom by
    obtain ⟨b, hb⟩ := h
    exact ⟨b, fun V W => isRMatrixBraiding_of_series hD hq hκ hsymm hroot
      ⟨hθ.nil, hθ.perm, ⟨b, hb⟩, fun i n _ => qFactorial_mul_series_replicate hq hθ i n⟩ (hb V W)⟩
  refine ⟨
    { braiding := braidingIso hq hκ hsymm hinj hθ hroot
      braiding_naturality_right := ?_
      braiding_naturality_left := ?_
      hexagon_forward := ?_
      hexagon_reverse := ?_ },
    fun V W => ?_⟩
  · intro U V W f
    simp only [braidingIso_hom]
    exact tensorHom_comp_of_isFlipOnSingular hD hq (𝟙 U) f
      (isFlipOnSingular_braidingHom hq hκ hsymm hinj hθ hroot _ _)
      (isFlipOnSingular_braidingHom hq hκ hsymm hinj hθ hroot _ _)
  · intro U V f W
    simp only [braidingIso_hom]
    exact tensorHom_comp_of_isFlipOnSingular hD hq f (𝟙 W)
      (isFlipOnSingular_braidingHom hq hκ hsymm hinj hθ hroot _ _)
      (isFlipOnSingular_braidingHom hq hκ hsymm hinj hθ hroot _ _)
  · intro U V W
    simp only [braidingIso_hom]
    exact hexagon_forward_of_isFlipOnSingular hD hq hκ hsymm
      (isFlipOnSingular_braidingHom hq hκ hsymm hinj hθ hroot _ _)
      (isFlipOnSingular_braidingHom hq hκ hsymm hinj hθ hroot _ _)
      (isFlipOnSingular_braidingHom hq hκ hsymm hinj hθ hroot _ _)
  · intro U V W
    simp only [braidingIso_hom]
    exact hexagon_reverse_of_isFlipOnCosingular hD hq hκ
      (isFlipOnCosingular_braidingHom hq hκ hsymm hinj hθ hroot _ _)
      (isFlipOnCosingular_braidingHom hq hκ hsymm hinj hθ hroot _ _)
      (isFlipOnCosingular_braidingHom hq hκ hsymm hinj hθ hroot _ _)
  · show IsSeriesMap κ θ (braidingIso hq hκ hsymm hinj hθ hroot V W).hom
    rw [braidingIso_hom]
    exact V.isSeriesMap_braidingHom W hκ hsymm hroot hq hinj hθ

end Canon.WeightRepresentation

end
