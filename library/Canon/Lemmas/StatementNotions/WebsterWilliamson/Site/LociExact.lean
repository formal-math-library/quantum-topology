import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.CubeModules
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocallyExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Small
import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant

/-!
# The functions on closed substacks and on their intersections

Let closed substacks of a closed substack of a quotient stack be given, all of them defined by
semi-invariant functions. The locally constant functions on the intersections of these substacks
form a cube of sheaves. The complex of this cube is exact in positive degrees: near a point a
section is given by its values at the point, and these are a cochain of a simplex.

## Main definitions and results

* `WebsterWilliamson.QuotientStack.locallyConstantFunctor`: the restriction of locally constant
  functions.
* `WebsterWilliamson.QuotientStack.exactAt_cubeComplex`: the complex of the functions on the
  intersections is exact in positive degrees.
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson StatementNotions.WebsterWilliamson.Edge

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {m : ℕ} {M : Type*} [AddCommGroup M]

theorem edgeSign_mul_self (a : Fin m) (T : Finset (Fin m)) : edgeSign a T * edgeSign a T = 1 := by
  rw [edgeSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The cochains of a simplex form an exact complex. -/
theorem exists_cochain {W : Set (Finset (Fin m))} {b : Fin m} (hW : ∀ T ∈ W, insert b T ∈ W) {n : ℕ}
    {f : Finset (Fin m) → M} (hf : ∀ U ∈ W, U.card = n + 1 →
      ∑ a ∈ U, edgeSign a U • f (U.erase a) = 0) :
    ∃ g : Finset (Fin m) → M, ∀ T ∈ W, T.card = n →
      ∑ a ∈ T, edgeSign a T • g (T.erase a) = f T := by
  refine ⟨fun V => if b ∈ V then 0 else edgeSign b V • f (insert b V), fun T hT hn => ?_⟩
  by_cases hb : b ∈ T
  · rw [Finset.sum_eq_single_of_mem b hb fun a ha hab => ?_]
    · simp [Finset.insert_erase hb, smul_smul, edgeSign_erase, edgeSign_mul_self]
    · simp [hb, hab.symm]
  · have h := hf _ (hW T hT) (by rw [Finset.card_insert_of_notMem hb, hn])
    rw [Finset.sum_insert hb, Finset.erase_insert hb, add_eq_zero_iff_eq_neg,
      ← edgeSign_erase b (insert b T), Finset.erase_insert hb] at h
    have h' : f T =
        -edgeSign b T • ∑ a ∈ T, edgeSign a (insert b T) • f ((insert b T).erase a) := by
      rw [neg_smul, ← smul_neg, ← h, smul_smul, edgeSign_mul_self, one_smul]
    rw [h', Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hab : b ≠ a := fun h => hb (h ▸ ha)
    have hb' : b ∉ T.erase a := fun h => hb (Finset.mem_of_mem_erase h)
    have h₁ := edgeSign_mul_edgeSign_insert (Finset.notMem_erase a T) hb' hab.symm
    have h₂ := edgeSign_mul_self b T
    have h₃ := edgeSign_mul_self b (T.erase a)
    rw [Finset.insert_erase ha, edgeSign_erase, ← Finset.erase_insert_of_ne hab,
      edgeSign_erase] at h₁
    beta_reduce
    rw [if_neg hb', ← Finset.erase_insert_of_ne hab, smul_smul, smul_smul]
    congr 1
    linear_combination edgeSign b (T.erase a) * edgeSign b T * h₁ -
      edgeSign a T * edgeSign b (T.erase a) * h₂ - edgeSign a (insert b T) * edgeSign b T * h₃

end StatementNotions.WebsterWilliamson.Edge

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

theorem Chart.isClosed_locus (Z : Set (SemiInvariant S)) (p : Chart S F) :
    IsClosed (p.locus Z) := by
  convert PrimeSpectrum.isClosed_zeroLocus ((fun c : SemiInvariant S => c.value p.point) '' Z)
  ext P
  exact Set.image_subset_iff.symm

variable [Fintype k] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R)
  (θ : Aut M)

variable (F) in
/-- The restriction of locally constant functions to smaller closed substacks. -/
def locallyConstantFunctor :
    Set (SemiInvariant S) ⥤ Sheaf (etaleTopology S F) (ModuleCat.{0} R) where
  obj Z := locallyConstantSheaf F M θ Z
  map h := ObjectProperty.homMk
    { app _ := ModuleCat.ofHom (LocallyConstant.comapₗ R
        ⟨Set.inclusion fun _ hP c hc => hP c (leOfHom h hc), continuous_inclusion _⟩)
      naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (F) in
/-- The restriction map for two closed substacks. -/
abbrev locallyConstantRestriction {Z Z' : Set (SemiInvariant S)} (h : Z ⊆ Z') :
    locallyConstantSheaf F M θ Z ⟶ locallyConstantSheaf F M θ Z' :=
  (locallyConstantFunctor F M θ).map (homOfLE h)

/-- The value of a locally constant function at a point. -/
def evalAt {Z : Set (SemiInvariant S)} {p : Chart S F} {P : PrimeSpectrum p.ring}
    (hP : P ∈ p.locus Z) :
    ((locallyConstantFunctor F M θ).obj Z).obj.obj (.op p) →ₗ[R] M.obj (.op p.level) :=
  LocallyConstant.evalₗ R (⟨P, hP⟩ : p.locus Z)

variable {m : ℕ} (Z : Finset (Fin m) ⥤ Set (SemiInvariant S)) (c : ℤ) {p : Chart S F}

/-- The term of degree `c` of the complex of the functions on the intersections. -/
abbrev layerSheaf : Sheaf (etaleTopology S F) (ModuleCat.{0} R) :=
  ⨁ fun T : Layer m c ↦ (Z ⋙ locallyConstantFunctor F M θ).obj T.1

variable {c}

/-- The functions on one of the intersections. -/
abbrev toVertex (T : Layer m c) :
    layerSheaf M θ Z c ⟶ (Z ⋙ locallyConstantFunctor F M θ).obj T.1 :=
  biproduct.π (fun T : Layer m c ↦ (Z ⋙ locallyConstantFunctor F M θ).obj T.1) T

variable {M θ Z}

open Classical in
/-- The values of a section of the complex at a point. -/
def cubeValue (P : PrimeSpectrum p.ring) (T : Finset (Fin m)) :
    (layerSheaf M θ Z c).obj.obj (.op p) →ₗ[R] M.obj (.op p.level) :=
  if h : (T.card : ℤ) = c ∧ P ∈ p.locus (Z.obj T) then
    evalAt M θ h.2 ∘ₗ ((toVertex M θ Z ⟨T, h.1⟩).hom.app (.op p)).hom
  else 0

theorem cubeValue_cubeD {c' : ℤ} (h : c + 1 = c') (x : (layerSheaf M θ Z c).obj.obj (.op p))
    {P : PrimeSpectrum p.ring} {T : Finset (Fin m)} (hT : (T.card : ℤ) = c')
    (hP : P ∈ p.locus (Z.obj T)) :
    cubeValue P T ((cubeD (Z ⋙ locallyConstantFunctor F M θ) c c').hom.app (.op p) x) =
      ∑ a ∈ T, edgeSign a T • cubeValue P (T.erase a) x := by
  let G := Z ⋙ locallyConstantFunctor F M θ
  let φ : ((⨁ fun T : Layer m c ↦ G.obj T.1) ⟶ G.obj T) →+ M.obj (.op p.level) :=
    .mk' (fun g => evalAt M θ hP (g.hom.app (.op p) x)) fun g g' => map_add (evalAt M θ hP) _ _
  rw [cubeValue, dif_pos ⟨hT, hP⟩]
  refine (congrArg φ (cubeD_π G h ⟨T, hT⟩)).trans ((map_sum φ _ _).trans (Eq.trans ?_
    (Finset.sum_coe_sort T fun a => edgeSign a T • cubeValue P (T.erase a) x)))
  refine Finset.sum_congr rfl fun a _ => ?_
  have hP' : P ∈ p.locus (Z.obj (T.erase a)) := fun c hc =>
    hP c (leOfHom (Z.map (homOfLE (Finset.erase_subset a.1 T))) hc)
  rw [map_zsmul, cubeValue, dif_pos ⟨card_erase_layer h ⟨T, hT⟩ a.2, hP'⟩]
  rfl

theorem exists_cubeValue_eq (g : Finset (Fin m) → M.obj (.op p.level)) :
    ∃ y : (layerSheaf M θ Z c).obj.obj (.op p), ∀ (T : Finset (Fin m)) (P : PrimeSpectrum p.ring),
      (T.card : ℤ) = c → P ∈ p.locus (Z.obj T) → cubeValue P T y = g T := by
  let G := Z ⋙ locallyConstantFunctor F M θ
  let ι (V : Layer m c) := biproduct.ι (fun T : Layer m c ↦ G.obj T.1) V
  let s (V : Layer m c) : LocallyConstant (p.locus (Z.obj V.1)) (M.obj (.op p.level)) :=
    .const _ (g V.1)
  refine ⟨∑ V, (ι V).hom.app (.op p) (s V), fun T P hT hP => ?_⟩
  have key (V : Layer m c) :
      cubeValue (Z := Z) (M := M) (θ := θ) P T ((ι V).hom.app (.op p) (s V)) =
        evalAt M θ hP ((ι V ≫ toVertex M θ Z ⟨T, hT⟩).hom.app (.op p) (s V)) := by
    rw [cubeValue, dif_pos ⟨hT, hP⟩]
    rfl
  rw [map_sum, Finset.sum_eq_single_of_mem ⟨T, hT⟩ (Finset.mem_univ _) fun V _ hV => ?_]
  · rw [key, biproduct.ι_π_self]
    rfl
  · rw [key, biproduct.ι_π_ne _ hV]
    exact map_zero (evalAt M θ hP)

theorem isOpen_cubeValue_eq_zero (x : (layerSheaf M θ Z c).obj.obj (.op p)) :
    IsOpen {P | ∀ T, cubeValue P T x = 0} := by
  simp only [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun T => ?_
  by_cases hT : (T.card : ℤ) = c
  · let s : LocallyConstant (p.locus (Z.obj T)) (M.obj (.op p.level)) :=
      (toVertex M θ Z ⟨T, hT⟩).hom.app (.op p) x
    have h := (Chart.isClosed_locus (Z.obj T) p).isClosedMap_subtype_val _
      (s.isLocallyConstant.isOpen_fiber 0).isClosed_compl
    convert h.isOpen_compl
    ext P
    by_cases hP : P ∈ p.locus (Z.obj T)
    · have : cubeValue P T x = s ⟨P, hP⟩ := by
        rw [cubeValue, dif_pos ⟨hT, hP⟩]
        rfl
      simp [this, hP]
    · simp [cubeValue, hP]
  · convert isOpen_univ
    ext P
    simp [cubeValue, hT]

theorem eq_zero_of_toVertex {x : (layerSheaf M θ Z c).obj.obj (.op p)}
    (hx : ∀ T, (toVertex M θ Z T).hom.app (.op p) x = 0) : x = 0 := by
  let φ : (layerSheaf M θ Z c ⟶ layerSheaf M θ Z c) →+ (layerSheaf M θ Z c).obj.obj (.op p) :=
    .mk' (fun g => g.hom.app (.op p) x) fun g g' => rfl
  refine (congrArg φ (biproduct.total (f := fun T : Layer m c ↦
    (Z ⋙ locallyConstantFunctor F M θ).obj T.1))).symm.trans ((map_sum φ _ _).trans ?_)
  refine Finset.sum_eq_zero fun T _ => ?_
  exact (congrArg ((biproduct.ι (fun T : Layer m c ↦
    (Z ⋙ locallyConstantFunctor F M θ).obj T.1) T).hom.app (.op p)) (hx T)).trans (map_zero _)

/-- A section whose values at a point are zero vanishes near the point. -/
theorem exists_map_eq_zero {x : (layerSheaf M θ Z c).obj.obj (.op p)} {P : PrimeSpectrum p.ring}
    (hx : ∀ T, cubeValue P T x = 0) : ∃ (q : Chart S F) (f : q ⟶ p), Chart.IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        (layerSheaf M θ Z c).obj.map f.op x = 0 := by
  obtain ⟨_, ⟨g, rfl⟩, hg, hg'⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show P ∈ {P | ∀ T, cubeValue P T x = 0} from hx) (isOpen_cubeValue_eq_zero x)
  have : Algebra.Etale p.ring (Localization.Away g) := .of_isLocalizationAway g
  let f := p.ofEtaleMap (Localization.Away g)
  have hr : Set.range (PrimeSpectrum.comap f.algHom.toRingHom) = PrimeSpectrum.basicOpen g :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
  refine ⟨_, f, p.isEtale_ofEtaleMap _, hr ▸ hg, eq_zero_of_toVertex fun T => ?_⟩
  let s : LocallyConstant (p.locus (Z.obj T.1)) (M.obj (.op p.level)) :=
    (toVertex M θ Z T).hom.app (.op p) x
  refine (ConcreteCategory.congr_hom ((toVertex M θ Z T).hom.naturality f.op) x).trans
    (LocallyConstant.ext fun Q => ?_)
  have hs : s (Chart.locusMap (Z.obj T.1) f Q) = 0 := by
    have := hg' (hr ▸ Set.mem_range_self Q.1) T.1
    rw [cubeValue, dif_pos ⟨T.2, (Chart.locusMap (Z.obj T.1) f Q).2⟩] at this
    exact this
  exact (congrArg (valueMap M θ f) hs).trans (map_zero _)

/-- At a point the values of a cocycle are those of a coboundary. -/
theorem exists_cubeValue_sub_eq_zero (hZ : ∀ T, Z.obj T ⊆ Z.obj ∅ ∪ ⋃ b ∈ T, Z.obj {b}) {c' : ℤ}
    (hc : c' + 1 = c) (hc' : 0 < c) {x : (layerSheaf M θ Z c).obj.obj (.op p)}
    (hx : (cubeD (Z ⋙ locallyConstantFunctor F M θ) c (c + 1)).hom.app (.op p) x = 0)
    (P : PrimeSpectrum p.ring) : ∃ y : (layerSheaf M θ Z c').obj.obj (.op p), ∀ T, cubeValue P T
      (x - (cubeD (Z ⋙ locallyConstantFunctor F M θ) c' c).hom.app (.op p) y) = 0 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc'.le
  by_cases h : ∃ T : Finset (Fin m), (T.card : ℤ) = n ∧ P ∈ p.locus (Z.obj T)
  · obtain ⟨T₀, hT₀, hP₀⟩ := h
    obtain ⟨b, hb⟩ : T₀.Nonempty := by
      rw [← Finset.card_pos]
      omega
    have mono {T T' : Finset (Fin m)} (h : T ⊆ T') (h' : P ∈ p.locus (Z.obj T')) :
        P ∈ p.locus (Z.obj T) := fun c hc => h' c (leOfHom (Z.map (homOfLE h)) hc)
    have hW (T : Finset (Fin m)) (hT : P ∈ p.locus (Z.obj T)) :
        P ∈ p.locus (Z.obj (insert b T)) := by
      intro e he
      obtain he | he := hZ _ he
      · exact mono (Finset.empty_subset _) hT e he
      · obtain ⟨b', hb', he'⟩ := Set.mem_iUnion₂.1 he
        obtain rfl | hb' := Finset.mem_insert.1 hb'
        · exact mono (Finset.singleton_subset_iff.2 hb) hP₀ e he'
        · exact mono (Finset.singleton_subset_iff.2 hb') hT e he'
    obtain ⟨g, hg⟩ := exists_cochain (W := {T | P ∈ p.locus (Z.obj T)}) (n := n)
      (f := fun T => cubeValue P T x) hW fun U hU hn => by
        have h := cubeValue_cubeD (M := M) (θ := θ) (Z := Z) rfl x (by exact_mod_cast hn) hU
        rw [← h, hx, map_zero]
    obtain ⟨y, hy⟩ := exists_cubeValue_eq (M := M) (θ := θ) (Z := Z) (c := c') g
    refine ⟨y, fun T => ?_⟩
    by_cases hT : (T.card : ℤ) = n ∧ P ∈ p.locus (Z.obj T)
    · rw [map_sub, cubeValue_cubeD hc y hT.1 hT.2, ← hg T hT.2 (by exact_mod_cast hT.1),
        sub_eq_zero]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hy _ P (card_erase_layer hc ⟨T, hT.1⟩ ha) (mono (Finset.erase_subset a T) hT.2)]
    · rw [cubeValue, dif_neg hT, LinearMap.zero_apply]
  · refine ⟨0, fun T => ?_⟩
    rw [cubeValue, dif_neg fun h' => h ⟨T, h'⟩, LinearMap.zero_apply]

/-- **The complex of the functions on the intersections of closed substacks is exact in positive
degrees.** -/
theorem exactAt_cubeComplex (hZ : ∀ T, Z.obj T ⊆ Z.obj ∅ ∪ ⋃ b ∈ T, Z.obj {b}) (hc : 0 < c) :
    (cubeComplex.obj (Z ⋙ locallyConstantFunctor F M θ)).ExactAt c := by
  rw [HomologicalComplex.exactAt_iff' _ (c - 1) c (c + 1) (by simp) (by simp)]
  refine exact_of_locally _ fun p (x : (layerSheaf M θ Z c).obj.obj (.op p)) hx => ?_
  let δ := cubeD (Z ⋙ locallyConstantFunctor F M θ) (c - 1) c
  have hδ {q r : Chart S F} (f : r ⟶ q) (y : (layerSheaf M θ Z (c - 1)).obj.obj (.op q)) :
      δ.hom.app (.op r) ((layerSheaf M θ Z (c - 1)).obj.map f.op y) =
        (layerSheaf M θ Z c).obj.map f.op (δ.hom.app (.op q) y) :=
    ConcreteCategory.congr_hom (δ.hom.naturality f.op) y
  refine ⟨{ arrows := fun q f => ∃ y, δ.hom.app (.op q) y = (layerSheaf M θ Z c).obj.map f.op x,
            downward_closed := ?_ }, fun P => ?_, fun _ _ h => h⟩
  · rintro q r f ⟨y, hy⟩ g
    refine ⟨_, (hδ g y).trans ((congrArg ((layerSheaf M θ Z c).obj.map g.op) hy).trans ?_)⟩
    exact (ConcreteCategory.congr_hom ((layerSheaf M θ Z c).obj.map_comp f.op g.op) x).symm
  · obtain ⟨y, hy⟩ := exists_cubeValue_sub_eq_zero hZ (sub_add_cancel c 1) hc hx P
    obtain ⟨q, f, hf, hP, h⟩ := exists_map_eq_zero hy
    exact ⟨q, f, ⟨_, (hδ f y).trans (sub_eq_zero.1 ((map_sub _ _ _).symm.trans h)).symm⟩, hf, hP⟩

end WebsterWilliamson.QuotientStack
