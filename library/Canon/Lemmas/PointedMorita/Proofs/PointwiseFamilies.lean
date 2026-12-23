import Canon.Bridge.Proofs.InfinityCat.RestrictionEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.Operators.Evaluation
import Canon.Lemmas.SatakeTheory.PowerFamily.Basic

/-!
# Restriction of maps into symmetric monoidal infinity-categories

A family of maps to a symmetric monoidal infinity-category `C` over pointed finite sets, with
parameters in a simplicial set `K`, is one map to the pointwise structure on the functors from `K`
to `C`.  So if maps on `W` extend along `f : W ⟶ X`, uniquely up to equivalence, for every symmetric
monoidal infinity-category of a class that contains the pointwise structures of its members, then
restriction along `f` is an equivalence of infinity-categories of maps.

## Main results

* `InfinityCat.Operators.toPointwise`: a family as a map to the pointwise structure.
* `InfinityCat.Operators.isCoCartesianEdge_pointwise_iff`: the coCartesian edges of the pointwise
  structure are those with coCartesian values.
* `InfinityCat.Operators.exists_isEquivalence_restriction`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.Operators

open MonoidalClosed (curry uncurry)

variable {C : SymmetricMonoidalInfinityCategory.{u}} {W X K : SSet.{u}} {p : X ⟶ NFin.{u}}

/-- A family of maps over pointed finite sets, as a map to the pointwise structure. -/
def toPointwise (G : X ⊗ K ⟶ C.total) (hG : G ≫ C.proj = fst X K ≫ p) : X ⟶ (pointwise C K).total :=
  pullback.lift (curry (lift (snd K X) (fst K X) ≫ G)) p (by
    rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left, Category.assoc,
      hG, lift_fst_assoc, whiskerLeft_snd])

theorem toPointwise_fun (G : X ⊗ K ⟶ C.total) (hG : G ≫ C.proj = fst X K ≫ p) :
    toPointwise G hG ≫ pointwiseFun C K = curry (lift (snd K X) (fst K X) ≫ G) :=
  pullback.lift_fst _ _ _

theorem toPointwise_proj (G : X ⊗ K ⟶ C.total) (hG : G ≫ C.proj = fst X K ≫ p) :
    toPointwise G hG ≫ (pointwise C K).proj = p :=
  pullback.lift_snd _ _ _

theorem toPointwise_eval (G : X ⊗ K ⟶ C.total) (hG : G ≫ C.proj = fst X K ≫ p) (k : K _⦋0⦌) :
    toPointwise G hG ≫ pointwiseEvalMap C K k = lift (𝟙 X) (SSet.const k) ≫ G := by
  rw [pointwiseEvalMap, ← Category.assoc, comp_lift, toPointwise_fun, comp_const,
    ← Category.id_comp (curry _), ← lift_whiskerLeft, Category.assoc,
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app, ← Category.assoc, comp_lift, lift_snd, lift_fst]

variable (C K) in
/-- The values of the maps out of `K`. -/
def pointwiseValue : (pointwise C K).total ⊗ K ⟶ C.total :=
  lift (snd _ K) (fst _ K ≫ pointwiseFun C K) ≫ (ihom.ev K).app C.total

theorem pointwiseValue_proj : pointwiseValue C K ≫ C.proj = fst _ K ≫ (pointwise C K).proj := by
  rw [pointwiseValue, Category.assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc, Category.assoc,
    pointwiseFun_comp, ← Category.assoc (fst _ K), ← lift_whiskerLeft_assoc,
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app, lift_snd]

theorem toPointwise_value (G : X ⊗ K ⟶ C.total) (hG : G ≫ C.proj = fst X K ≫ p) :
    toPointwise G hG ▷ K ≫ pointwiseValue C K = G := by
  rw [pointwiseValue, ← Category.assoc, comp_lift, whiskerRight_snd, whiskerRight_fst_assoc,
    toPointwise_fun, ← lift_whiskerLeft, Category.assoc,
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app, ← Category.assoc, comp_lift, lift_snd, lift_fst,
    lift_fst_snd, Category.id_comp]

theorem comp_toPointwise (a : W ⟶ X) (G : X ⊗ K ⟶ C.total) (hG : G ≫ C.proj = fst X K ≫ p) :
    a ≫ toPointwise G hG = toPointwise (p := a ≫ p) (a ▷ K ≫ G) (by
      rw [Category.assoc, hG, whiskerRight_fst_assoc]) := by
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (toPointwise_fun G hG)).trans
      (Eq.trans ?_ (toPointwise_fun _ _).symm))
    rw [← MonoidalClosed.curry_natural_left, ← Category.assoc, ← Category.assoc]
    congr 1
  · exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (toPointwise_proj G hG)).trans
      (toPointwise_proj _ _).symm)

/-- The exchange of a parameter and time. -/
def exchange (X K : SSet.{u}) : (X ⊗ Δ[1]) ⊗ K ⟶ (X ⊗ K) ⊗ Δ[1] :=
  lift (fst _ _ ▷ K) (fst _ _ ≫ snd _ _)

/-- The exchange of time and a parameter. -/
def exchange' (X K : SSet.{u}) : (X ⊗ K) ⊗ Δ[1] ⟶ (X ⊗ Δ[1]) ⊗ K :=
  lift (fst _ _ ▷ Δ[1]) (fst _ _ ≫ snd _ _)

/-- An edge of the pointwise structure is coCartesian exactly when its values are. -/
theorem isCoCartesianEdge_pointwise_iff (e : (pointwise C K).total _⦋1⦌) :
    IsCoCartesianEdge (pointwise C K).proj e ↔
      ∀ k, IsCoCartesianEdge C.proj ((pointwiseEvalMap C K k).app _ e) := by
  refine ⟨fun he k => ?_, fun h => isCoCartesianEdge_pointwise C K e fun k =>
    pointwiseEvalMap_app_edge C K k e ▸ h k⟩
  obtain ⟨w, hw₁, hw₂, hw⟩ := exists_pointwise_lift C K ((pointwise C K).total.δ 1 e)
    ((pointwise C K).proj.app _ e) (δ_naturality_apply _ 1 e).symm
  exact SatakeTheory.isCoCartesianEdge_app_of_same_source (b := 𝟙 NFin.{u})
    ((pointwiseEvalMap_proj C K k).trans (Category.comp_id _).symm)
    (pointwise C K).isSymmetricMonoidal.isCoCartesianFibration
    C.isSymmetricMonoidal.isCoCartesianFibration he (isCoCartesianEdge_pointwise C K w hw)
    hw₁.symm hw₂ (pointwiseEvalMap_app_edge C K k w ▸ hw k)

/-- An edge of the pointwise structure over an invertible edge is invertible if its values are. -/
theorem isInvertibleEdge_pointwise {x y : (pointwise C K).total _⦋0⦌} (e : Edge x y)
    (hb : NFin.{u}.IsInvertibleEdge ((pointwise C K).proj.app _ e.edge))
    (he : ∀ k, IsInvertibleEdge (e.map (pointwiseEvalMap C K k))) : IsInvertibleEdge e := by
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have := (pointwise C K).isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
  have : Quasicategory (pointwise C K).total :=
    quasicategory_of_innerFibration (pointwise C K).proj
  refine (isInvertibleEdge_iff_edge e).2 (IsCoCartesianEdge.isInvertibleEdge_of_base inferInstance e
    ((isCoCartesianEdge_pointwise_iff _).2 fun k => ?_) hb)
  exact isCoCartesianEdge_of_isInvertibleEdge inferInstance (e.map _)
    ((isInvertibleEdge_iff_edge _).1 (he k))

theorem ι₀_exchange' (X K : SSet.{u}) : (ι₀ : X ⊗ K ⟶ _) ≫ exchange' X K = ι₀ ▷ K := by
  ext n z <;> rfl

theorem ι₁_exchange' (X K : SSet.{u}) : (ι₁ : X ⊗ K ⟶ _) ≫ exchange' X K = ι₁ ▷ K := by
  ext n z <;> rfl

/-- Equivalent families give equivalent maps to the pointwise structure. -/
theorem areNaturallyEquivalentOver_toPointwise {G G' : X ⊗ K ⟶ C.total}
    (hG : G ≫ C.proj = fst X K ≫ p) (hG' : G' ≫ C.proj = fst X K ≫ p)
    (h : AreNaturallyEquivalentOver C.proj G G') :
    AreNaturallyEquivalentOver (pointwise C K).proj (toPointwise G hG) (toPointwise G' hG') := by
  have := (pointwise C K).isSymmetricMonoidal.isCoCartesianFibration.1
  obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  have hH' : (exchange X K ≫ H) ≫ C.proj = fst (X ⊗ Δ[1]) K ≫ fst X Δ[1] ≫ p := by
    rw [Category.assoc, hq, hG]
    ext n z
    rfl
  refine areNaturallyEquivalentOver_of_transformation (toPointwise (exchange X K ≫ H) hH') ?_ ?_
    ?_ fun x => ?_
  · rw [comp_toPointwise]
    congr 1
  · rw [comp_toPointwise]
    congr 1
  · rw [toPointwise_proj, toPointwise_proj]
  · refine isInvertibleEdge_pointwise _ ?_ fun k => ?_
    · rw [Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc, toPointwise_proj,
        component_fst_comp]
      exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
    · refine isInvertibleEdge_of_edge_eq ?_ (hH (x, k))
      change SSet.yonedaEquiv _ = (pointwiseEvalMap C K k).app _ (SSet.yonedaEquiv _)
      rw [← SSet.yonedaEquiv_comp, Category.assoc, toPointwise_eval]
      congr 1

/-- Equivalent maps to the pointwise structure have equivalent values. -/
theorem areNaturallyEquivalentOver_value {φ φ' : X ⟶ (pointwise C K).total}
    (h : AreNaturallyEquivalentOver (pointwise C K).proj φ φ') :
    AreNaturallyEquivalentOver C.proj (φ ▷ K ≫ pointwiseValue C K)
      (φ' ▷ K ≫ pointwiseValue C K) := by
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  refine areNaturallyEquivalentOver_of_transformation (exchange' X K ≫ H ▷ K ≫ pointwiseValue C K)
    ?_ ?_ ?_ fun x => ?_
  · rw [← Category.assoc, ι₀_exchange', ← Category.assoc, ← comp_whiskerRight, h₀]
  · rw [← Category.assoc, ι₁_exchange', ← Category.assoc, ← comp_whiskerRight, h₁]
  · rw [Category.assoc, Category.assoc, pointwiseValue_proj, whiskerRight_fst_assoc, hq,
      Category.assoc, pointwiseValue_proj]
    ext n z
    rfl
  · refine isInvertibleEdge_of_edge_eq ?_ ((hH x.1).map (pointwiseEvalMap C K x.2))
    change (pointwiseEvalMap C K x.2).app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
    rw [← SSet.yonedaEquiv_comp]
    congr 1

/-- The value of a map to the pointwise structure at a vertex. -/
theorem comp_pointwiseEvalMap (φ : X ⟶ (pointwise C K).total) (k : K _⦋0⦌) :
    φ ≫ pointwiseEvalMap C K k = lift (𝟙 X) (SSet.const k) ≫ φ ▷ K ≫ pointwiseValue C K := by
  rw [pointwiseEvalMap, pointwiseValue]
  rfl

/-- **Restriction is an equivalence if maps extend uniquely.**  Let `𝒞` be a class of symmetric
monoidal infinity-categories that contains the pointwise structures of its members, and let `P` and
`Q` be properties of the maps out of `X` and out of `W` over pointed finite sets that are tested
pointwise.  If for every member of `𝒞` the maps with `Q` extend along `f : W ⟶ X` to maps with `P`,
uniquely up to equivalence over pointed finite sets, then restriction along `f` is an equivalence
from the infinity-category of maps with `P` to that of maps with `Q`. -/
theorem exists_isEquivalence_restriction (f : W ⟶ X) (p : X ⟶ NFin.{u})
    (𝒞 : Set SymmetricMonoidalInfinityCategory.{u}) (h𝒞 : ∀ C ∈ 𝒞, ∀ K, pointwise C K ∈ 𝒞)
    (P : ∀ C : SymmetricMonoidalInfinityCategory.{u}, (X ⟶ C.total) → Prop)
    (Q : ∀ C : SymmetricMonoidalInfinityCategory.{u}, (W ⟶ C.total) → Prop)
    (hP : ∀ C ∈ 𝒞, ∀ (K : SSet.{u}) (φ : X ⟶ (pointwise C K).total), φ ≫ (pointwise C K).proj = p →
      (P _ φ ↔ ∀ k, P C (φ ≫ pointwiseEvalMap C K k)))
    (hQ : ∀ C ∈ 𝒞, ∀ (K : SSet.{u}) (φ : W ⟶ (pointwise C K).total),
      φ ≫ (pointwise C K).proj = f ≫ p → (∀ k, Q C (φ ≫ pointwiseEvalMap C K k)) → Q _ φ)
    (hPQ : ∀ C ∈ 𝒞, ∀ φ : X ⟶ C.total, φ ≫ C.proj = p → P C φ → Q C (f ≫ φ))
    (ex : ∀ C ∈ 𝒞, ∀ ψ : W ⟶ C.total, ψ ≫ C.proj = f ≫ p → Q C ψ →
      ∃ φ : X ⟶ C.total, φ ≫ C.proj = p ∧ P C φ ∧ AreNaturallyEquivalentOver C.proj (f ≫ φ) ψ)
    (uniq : ∀ C ∈ 𝒞, ∀ φ φ' : X ⟶ C.total, φ ≫ C.proj = p → φ' ≫ C.proj = p → P C φ → P C φ' →
      AreNaturallyEquivalentOver C.proj (f ≫ φ) (f ≫ φ') → AreNaturallyEquivalentOver C.proj φ φ')
    (C : SymmetricMonoidalInfinityCategory.{u}) (hC : C ∈ 𝒞) :
    ∃ R : ((fibre ((ihom X).map C.proj) (homVertexEquiv X _ p) ⊓
          fullSubcomplex ((ihom X).obj C.total) {φ | P C ((homVertexEquiv X _).symm φ)} :
            ((ihom X).obj C.total).Subcomplex) : SSet.{u}) ⟶
        ((fibre ((ihom W).map C.proj) (homVertexEquiv W _ (f ≫ p)) ⊓
          fullSubcomplex ((ihom W).obj C.total) {φ | Q C ((homVertexEquiv W _).symm φ)} :
            ((ihom W).obj C.total).Subcomplex) : SSet.{u}),
      R ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (MonoidalClosed.pre f).app C.total ∧
        IsEquivalence R := by
  have hq := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
  let T := fibre ((ihom W).map C.proj) (homVertexEquiv W _ (f ≫ p)) ⊓
    fullSubcomplex ((ihom W).obj C.total) {φ | Q C ((homVertexEquiv W _).symm φ)}
  have hT : uncurry T.ι ≫ C.proj = fst W _ ≫ f ≫ p := by
    rw [← MonoidalClosed.uncurry_natural_right]
    refine MonoidalClosed.curry_injective ?_
    rw [MonoidalClosed.curry_uncurry, HomologyTheories.curry_fst_comp]
    change (Subcomplex.homOfLE inf_le_left ≫ (fibre _ _).ι) ≫ _ = _
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
  obtain ⟨φ, hφ, hPφ, hφT⟩ := ex _ (h𝒞 C hC T) (toPointwise _ hT) (toPointwise_proj _ _)
    (hQ C hC _ _ (toPointwise_proj _ _) fun t => by
      rw [toPointwise_eval, ← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      exact (vertex_mem_fullSubcomplex_iff _).1 t.2.2)
  have hφC : (φ ▷ _ ≫ pointwiseValue C T) ≫ C.proj = fst X _ ≫ p := by
    rw [Category.assoc, pointwiseValue_proj, whiskerRight_fst_assoc, hφ]
  have hφP (t : (T : SSet.{u}) _⦋0⦌) :
      P C (lift (𝟙 X) (SSet.const t) ≫ φ ▷ _ ≫ pointwiseValue C T) := by
    rw [← comp_pointwiseEvalMap]
    exact (hP C hC _ _ hφ).1 hPφ t
  have hres : AreNaturallyEquivalentOver C.proj (f ▷ _ ≫ φ ▷ _ ≫ pointwiseValue C T)
      (uncurry T.ι) := by
    have h := areNaturallyEquivalentOver_value hφT
    rw [toPointwise_value, comp_whiskerRight, Category.assoc] at h
    exact h
  have huniq (K : SSet.{u}) (G₁ G₂ : X ⊗ K ⟶ C.total) (h₁ : G₁ ≫ C.proj = fst X K ≫ p)
      (h₂ : G₂ ≫ C.proj = fst X K ≫ p) (hP₁ : ∀ k, P C (lift (𝟙 X) (SSet.const k) ≫ G₁))
      (hP₂ : ∀ k, P C (lift (𝟙 X) (SSet.const k) ≫ G₂))
      (h : AreNaturallyEquivalentOver C.proj (f ▷ K ≫ G₁) (f ▷ K ≫ G₂)) :
      AreNaturallyEquivalentOver C.proj G₁ G₂ := by
    have key := areNaturallyEquivalentOver_value (uniq _ (h𝒞 C hC K) (toPointwise G₁ h₁)
      (toPointwise G₂ h₂) (toPointwise_proj _ _) (toPointwise_proj _ _)
      ((hP C hC K _ (toPointwise_proj _ _)).2 fun k => by rw [toPointwise_eval]; exact hP₁ k)
      ((hP C hC K _ (toPointwise_proj _ _)).2 fun k => by rw [toPointwise_eval]; exact hP₂ k) (by
        rw [comp_toPointwise, comp_toPointwise]
        exact areNaturallyEquivalentOver_toPointwise _ _ h))
    rwa [toPointwise_value, toPointwise_value] at key
  have : @InnerFibration C.total (nerve FinPtd.{u}) C.proj := hq
  exact exists_isEquivalence_of_extension (C := FinPtd.{u}) f p _ _
    (fun ψ hψp hψ => (congrArg (Q C) (Equiv.symm_apply_apply _ _)).mpr
      (hPQ C hC ψ hψp ((congrArg (P C) (Equiv.symm_apply_apply _ _)).mp hψ)))
    (φ ▷ _ ≫ pointwiseValue C T) hφC
    (fun t => (congrArg (P C) (Equiv.symm_apply_apply _ _)).mpr (hφP t)) hres
    fun {K} _ G₁ G₂ h₁ h₂ hP₁ hP₂ h => huniq K G₁ G₂ h₁ h₂
      (fun k => (congrArg (P C) (Equiv.symm_apply_apply _ _)).mp (hP₁ k))
      (fun k => (congrArg (P C) (Equiv.symm_apply_apply _ _)).mp (hP₂ k)) h

end InfinityCat.Operators
