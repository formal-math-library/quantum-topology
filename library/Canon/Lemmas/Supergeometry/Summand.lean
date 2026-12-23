import Canon.Lemmas.Supergeometry.FunctionsSheaf.Universal
import Canon.Lemmas.Supergeometry.LocalSections
import Canon.Lemmas.Supergeometry.OpenSub
import Mathlib.Topology.Sets.Closeds

/-!
# Summands over closed and open sets

A closed and open set of the parameter space cuts a family of topological vector spaces into two
summands.

## Main definitions

* `Supermanifold.indicator K U`: the function on `U` that is one on `K` and zero elsewhere.
* `Supermanifold.ModuleSheaf.cut V K`: the family that is `V` over `K` and zero elsewhere.

## Main results

* `Supermanifold.ModuleSheaf.Cohomomorphism.IsPullback.cut`,
  `Supermanifold.ModuleSheaf.Bilinear.IsTensor.cut`: the summands of a pullback and of a tensor
  product.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable {S T : Supermanifold.{u}}

/-- Sections that agree on two open sets that cover the space are equal. -/
theorem ModuleSheaf.ext_cover (V : ModuleSheaf S) {U W W' : Opens S.space} (h : W ≤ U) (h' : W' ≤ U)
    (hU : U ≤ W ⊔ W') {x y : V.sections U} (e : V.restrict h x = V.restrict h y)
    (e' : V.restrict h' x = V.restrict h' y) : x = y := by
  let O : ULift.{u} Bool → Opens S.space := fun i => cond i.down W W'
  have hO : iSup O = U := le_antisymm (iSup_le fun i => by rcases i with ⟨_ | _⟩ <;> assumption)
    (hU.trans (sup_le (le_iSup O ⟨true⟩) (le_iSup O ⟨false⟩)))
  subst hO
  exact V.ext_restrict fun i => by rcases i with ⟨_ | _⟩ <;> assumption

/-- Over the empty set there is one section. -/
theorem ModuleSheaf.eq_of_isEmpty (V : ModuleSheaf S) {U : Opens S.space} (hU : ∀ x, x ∉ U)
    (x y : V.sections U) : x = y := by
  obtain rfl : iSup (PEmpty.elim : PEmpty.{u + 1} → Opens S.space) = U :=
    Opens.ext (Set.ext fun x => by simp [hU x])
  exact V.ext_restrict fun i => i.elim

theorem exists_indicator (K : Clopens S.space) : ∃ e : S.functions ⊤,
    S.restrict (le_top : K.toOpens ≤ ⊤) e = 1 ∧ S.restrict (le_top : Kᶜ.toOpens ≤ ⊤) e = 0 := by
  let O : ULift.{u} Bool → Opens S.space := fun i => cond i.down K.toOpens Kᶜ.toOpens
  have hO : iSup O = ⊤ := top_unique fun x _ => by
    by_cases hx : x ∈ K
    · exact Opens.mem_iSup.2 ⟨⟨true⟩, hx⟩
    · exact Opens.mem_iSup.2 ⟨⟨false⟩, hx⟩
  suffices ∀ W (hW : iSup O = W), ∃ e : S.functions W,
      S.restrict ((le_iSup O ⟨true⟩).trans hW.le) e = 1 ∧
        S.restrict ((le_iSup O ⟨false⟩).trans hW.le) e = 0 from this ⊤ hO
  rintro _ rfl
  have h : ∀ x, x ∉ O ⟨false⟩ ⊓ O ⟨true⟩ := fun x hx => hx.1 hx.2
  have h' : ∀ x, x ∉ O ⟨true⟩ ⊓ O ⟨false⟩ := fun x hx => hx.2 hx.1
  obtain ⟨e, he, -⟩ := S.glue O (fun i => by
    rcases i with ⟨_ | _⟩
    exacts [0, 1]) fun i j => by
      rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩
      exacts [rfl, (functionsSheaf S).eq_of_isEmpty h _ _, (functionsSheaf S).eq_of_isEmpty h' _ _,
        rfl]
  exact ⟨e, he ⟨true⟩, he ⟨false⟩⟩

/-- The function on `U` that is one on the closed and open set `K` and zero elsewhere. -/
def indicator (K : Clopens S.space) (U : Opens S.space) : S.functions U :=
  S.restrict le_top (exists_indicator K).choose

theorem restrict_indicator (K : Clopens S.space) {U U' : Opens S.space} (h : U ≤ U') :
    S.restrict h (indicator K U') = indicator K U :=
  S.restrict_restrict h le_top _

theorem indicator_of_le {K : Clopens S.space} {U : Opens S.space} (h : U ≤ K.toOpens) :
    indicator K U = 1 := by
  rw [indicator, ← S.restrict_restrict h le_top, (exists_indicator K).choose_spec.1]
  exact map_one (S.restrict _).toAlgHom

theorem indicator_of_le_compl {K : Clopens S.space} {U : Opens S.space} (h : U ≤ Kᶜ.toOpens) :
    indicator K U = 0 := by
  rw [indicator, ← S.restrict_restrict h le_top, (exists_indicator K).choose_spec.2]
  exact map_zero (S.restrict _).toAlgHom

theorem eq_indicator {K : Clopens S.space} {U : Opens S.space} {a : S.functions U}
    (h : S.restrict (inf_le_left : U ⊓ K.toOpens ≤ U) a = 1)
    (h' : S.restrict (inf_le_left : U ⊓ Kᶜ.toOpens ≤ U) a = 0) : a = indicator K U := by
  refine (functionsSheaf S).ext_cover (inf_le_left : U ⊓ K.toOpens ≤ U)
    (inf_le_left : U ⊓ Kᶜ.toOpens ≤ U)
    (fun x hx => (em (x ∈ K)).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩) ?_ ?_
  · exact h.trans ((restrict_indicator K _).trans (indicator_of_le inf_le_right)).symm
  · exact h'.trans ((restrict_indicator K _).trans (indicator_of_le_compl inf_le_right)).symm

theorem indicator_congr {K L : Clopens S.space} {U : Opens S.space} (h : ∀ x ∈ U, x ∈ K ↔ x ∈ L) :
    indicator K U = indicator L U :=
  eq_indicator
    ((restrict_indicator K _).trans (indicator_of_le fun x hx => (h x hx.1).2 hx.2))
    ((restrict_indicator K _).trans (indicator_of_le_compl fun x hx => mt (h x hx.1).1 hx.2))

theorem parity_indicator (K : Clopens S.space) (U : Opens S.space) :
    (S.functions U).parity (indicator K U) = indicator K U :=
  eq_indicator
    (by rw [(S.restrict _).map_parity, restrict_indicator, indicator_of_le inf_le_right, map_one])
    (by rw [(S.restrict _).map_parity, restrict_indicator, indicator_of_le_compl inf_le_right,
      map_zero])

theorem indicator_mul (K L : Clopens S.space) (U : Opens S.space) :
    (indicator K U * indicator L U : S.functions U) = indicator (K ⊓ L) U := by
  refine (functionsSheaf S).ext_cover (inf_le_left : U ⊓ K.toOpens ≤ U)
    (inf_le_left : U ⊓ Kᶜ.toOpens ≤ U)
    (fun x hx => (em (x ∈ K)).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩) ?_ ?_
  · refine (map_mul (S.restrict _).toAlgHom _ _).trans
      (Eq.trans ?_ (restrict_indicator (K ⊓ L) inf_le_left).symm)
    exact (congrArg₂ (· * ·) ((restrict_indicator K _).trans (indicator_of_le inf_le_right))
      (restrict_indicator L _)).trans ((one_mul _).trans
        (indicator_congr fun x hx => ⟨fun h => ⟨hx.2, h⟩, fun h => h.2⟩))
  · refine (map_mul (S.restrict _).toAlgHom _ _).trans
      (Eq.trans ?_ (restrict_indicator (K ⊓ L) inf_le_left).symm)
    exact (congrArg (· * _) ((restrict_indicator K _).trans
      (indicator_of_le_compl inf_le_right))).trans ((zero_mul _).trans
        (indicator_of_le_compl (K := K ⊓ L) (U := U ⊓ Kᶜ.toOpens) fun x hx h => hx.2 h.1).symm)

theorem pullback_indicator (f : Hom T S) {K : Clopens S.space} {K' : Clopens T.space}
    (h : ∀ t, t ∈ K' ↔ f t ∈ K) (U : Opens S.space) :
    f.pullback U (indicator K U) = indicator K' (Opens.comap f.toContinuousMap U) := by
  have h₁ : Opens.comap f.toContinuousMap U ⊓ K'.toOpens ≤
      Opens.comap f.toContinuousMap (U ⊓ K.toOpens) := fun t ht => ⟨ht.1, (h t).1 ht.2⟩
  have h₂ : Opens.comap f.toContinuousMap U ⊓ K'ᶜ.toOpens ≤
      Opens.comap f.toContinuousMap (U ⊓ Kᶜ.toOpens) := fun t ht => ⟨ht.1, mt (h t).2 ht.2⟩
  refine eq_indicator ?_ ?_
  · have e := f.pullback_restrict (inf_le_left : U ⊓ K.toOpens ≤ U) (indicator K U)
    rw [restrict_indicator, indicator_of_le inf_le_right] at e
    exact (T.restrict_restrict h₁ _ _).symm.trans ((congrArg (T.restrict h₁) (e.symm.trans
      (map_one (f.pullback _).toAlgHom))).trans (map_one (T.restrict h₁).toAlgHom))
  · have e := f.pullback_restrict (inf_le_left : U ⊓ Kᶜ.toOpens ≤ U) (indicator K U)
    rw [restrict_indicator, indicator_of_le_compl inf_le_right] at e
    exact (T.restrict_restrict h₂ _ _).symm.trans ((congrArg (T.restrict h₂) (e.symm.trans
      (map_zero (f.pullback _).toAlgHom))).trans (map_zero (T.restrict h₂).toAlgHom))

namespace ModuleSheaf

variable (V : ModuleSheaf S) (K : Clopens S.space)

theorem indicator_smul_smul {U : Opens S.space} (a : S.functions U) (x : V.sections U) :
    indicator K U • a • x = a • indicator K U • x := by
  rw [smul_smul, smul_smul, (S.functions U).even_comm _ a (parity_indicator K U)]

/-- The sections that vanish outside `K`. -/
def cutSections (U : Opens S.space) : Submodule (S.functions U) (V.sections U) where
  carrier := {x | indicator K U • x = x}
  add_mem' hx hy := (smul_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  zero_mem' := smul_zero _
  smul_mem' a x hx := (V.indicator_smul_smul K a x).trans (congrArg (a • ·) hx)

theorem isClosed_cutSections (U : Opens S.space) :
    IsClosed (V.cutSections K U : Set (V.sections U)) := by
  let := functionsTopology S U
  exact isClosed_eq ((V.continuous_smul U).comp (continuous_const.prodMk continuous_id))
    continuous_id

variable {K} in
theorem parity_mem_cutSections {U : Opens S.space} {x : V.sections U}
    (hx : x ∈ V.cutSections K U) : V.parity U x ∈ V.cutSections K U :=
  (congrArg (· • V.parity U x) (parity_indicator K U)).symm.trans
    ((V.parity_smul U _ x).symm.trans (congrArg (V.parity U) hx))

variable {K} in
theorem restrict_mem_cutSections {U U' : Opens S.space} (h : U ≤ U') {x : V.sections U'}
    (hx : x ∈ V.cutSections K U') : V.restrict h x ∈ V.cutSections K U :=
  (congrArg (· • V.restrict h x) (restrict_indicator K h)).symm.trans
    ((V.restrict_smul h _ x).symm.trans (congrArg (V.restrict h) hx))

/-- The family that is `V` over the closed and open set `K` and zero elsewhere. -/
def cut : ModuleSheaf S where
  sections U := V.cutSections K U
  isUniformAddGroup U := inferInstanceAs (IsUniformAddGroup (V.cutSections K U).toAddSubgroup)
  completeSpace U := (V.isClosed_cutSections K U).completeSpace_coe
  locallyConvexSpace U := .induced ((V.cutSections K U).subtype.restrictScalars ℝ)
  continuousRealSMul U := ⟨continuous_induced_rng.2
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))⟩
  continuous_smul U := by
    let := functionsTopology S U
    exact continuous_induced_rng.2 ((V.continuous_smul U).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  parity U :=
    { toFun := fun x => ⟨V.parity U x.1, V.parity_mem_cutSections x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (V.parity U) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (V.parity U) c x.1) }
  parity_parity U x := Subtype.ext (V.parity_parity U x.1)
  parity_smul U a x := Subtype.ext (V.parity_smul U a x.1)
  continuous_parity U :=
    continuous_induced_rng.2 ((V.continuous_parity U).comp continuous_subtype_val)
  restrict h :=
    { toFun := fun x => ⟨V.restrict h x.1, V.restrict_mem_cutSections h x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (V.restrict h) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (V.restrict h) c x.1) }
  restrict_refl U x := Subtype.ext (V.restrict_refl U x.1)
  restrict_restrict h h' x := Subtype.ext (V.restrict_restrict h h' x.1)
  restrict_smul h a x := Subtype.ext (V.restrict_smul h a x.1)
  restrict_parity h x := Subtype.ext (V.restrict_parity h x.1)
  continuous_restrict h :=
    continuous_induced_rng.2 ((V.continuous_restrict h).comp continuous_subtype_val)
  glue U x hx := by
    obtain ⟨y, hy, hu⟩ := V.glue U (fun i => (x i).1) fun i j => congrArg Subtype.val (hx i j)
    refine ⟨⟨y, V.ext_restrict fun i => ?_⟩, fun i => Subtype.ext (hy i),
      fun z hz => Subtype.ext (hu z.1 fun i => congrArg Subtype.val (hz i))⟩
    rw [V.restrict_smul, restrict_indicator, hy]
    exact (x i).2
  isInducing_restrict {κ} U :=
    .of_comp (continuous_pi fun i => continuous_induced_rng.2
      ((V.continuous_restrict (le_iSup U i)).comp continuous_subtype_val)) (continuous_pi fun i =>
        continuous_subtype_val.comp (continuous_apply i))
          ((V.isInducing_restrict U).comp .subtypeVal)

/-- The inclusion of the part over `K`. -/
def cutIn : Operator (V.cut K) V where
  app U := (V.cutSections K U).subtype.restrictScalars ℝ
  continuous _ := continuous_subtype_val
  natural _ _ := rfl
  map_smul _ _ _ := rfl
  map_parity _ _ := rfl

variable {K} in
/-- The projection to the part over `K`, multiplied with the function that is one on `J`. -/
def cutOut {J : Clopens S.space} (hJ : J ≤ K) : Operator V (V.cut K) where
  app U :=
    { toFun := fun x => ⟨indicator J U • x, by
        change indicator K U • indicator J U • x = _
        rw [smul_smul, indicator_mul, inf_eq_right.2 hJ]⟩
      map_add' := fun x y => Subtype.ext (smul_add _ x y)
      map_smul' := fun r x => Subtype.ext (smul_comm _ r x) }
  continuous U := by
    let := functionsTopology S U
    exact continuous_induced_rng.2
      ((V.continuous_smul U).comp (continuous_const.prodMk continuous_id))
  natural h x := Subtype.ext ((congrArg (· • V.restrict h x) (restrict_indicator J h)).symm.trans
    (V.restrict_smul h _ x).symm)
  map_smul _ a x := Subtype.ext (V.indicator_smul_smul J a x)
  map_parity U x := Subtype.ext ((congrArg (· • V.parity U x) (parity_indicator J U)).symm.trans
    (V.parity_smul U _ x).symm)

variable {V K}

theorem cutOut_coe {U : Opens S.space} (x : (V.cut K).sections U) :
    (V.cutOut le_rfl).app U x.1 = x :=
  Subtype.ext x.2

/-- A map of families over a morphism, between the parts over `K` and its preimage. -/
def Cohomomorphism.cut {f : Hom T S} {W : ModuleSheaf T} (φ : Cohomomorphism f V W)
    {K' : Clopens T.space} (h : ∀ t, t ∈ K' ↔ f t ∈ K) :
    Cohomomorphism f (V.cut K) (W.cut K') where
  app U :=
    { toFun := fun x => ⟨φ.app U x.1,
        (congrArg (· • φ.app U x.1) (pullback_indicator f h U)).symm.trans
          ((φ.app_smul U _ x.1).symm.trans (congrArg (φ.app U) x.2))⟩
      map_zero' := Subtype.ext (map_zero (φ.app U))
      map_add' := fun x y => Subtype.ext (map_add (φ.app U) x.1 y.1) }
  continuous U := continuous_induced_rng.2 ((φ.continuous U).comp continuous_subtype_val)
  natural h x := Subtype.ext (φ.natural h x.1)
  app_smul U a x := Subtype.ext (φ.app_smul U a x.1)
  app_parity U x := Subtype.ext (φ.app_parity U x.1)

/-- A map of the part over `K`, extended by zero. -/
def Cohomomorphism.extend {f : Hom T S} {W : ModuleSheaf T} (φ : Cohomomorphism f (V.cut K) W) :
    Cohomomorphism f V W where
  app U := (φ.app U).comp ((V.cutOut le_rfl).app U).toAddMonoidHom
  continuous U := (φ.continuous U).comp ((V.cutOut le_rfl).continuous U)
  natural h x := (congrArg (φ.app _) ((V.cutOut le_rfl).natural h x)).trans (φ.natural h _)
  app_smul U a x := (congrArg (φ.app U) ((V.cutOut le_rfl).map_smul U a x)).trans (φ.app_smul U a _)
  app_parity U x := (congrArg (φ.app U) ((V.cutOut le_rfl).map_parity U x)).trans
    (φ.app_parity U _)

theorem Cohomomorphism.IsPullback.cut {f : Hom T S} {W : ModuleSheaf T}
    {φ : Cohomomorphism f V W} (hφ : φ.IsPullback) {K' : Clopens T.space}
    (h : ∀ t, t ∈ K' ↔ f t ∈ K) : (φ.cut h).IsPullback := by
  intro W' ψ
  obtain ⟨L, hL, hu⟩ := hφ W' ψ.extend
  refine ⟨L.comp (W.cutIn K'), fun U x => ?_, fun L' hL' => ?_⟩
  · exact (hL U x.1).trans (congrArg (ψ.app U) (cutOut_coe x))
  · have e : L'.comp (W.cutOut le_rfl) = L := hu _ fun U x => by
      refine Eq.trans (congrArg (L'.app _) (Subtype.ext ?_)) (hL' U ((V.cutOut le_rfl).app U x))
      exact (congrArg (· • φ.app U x) (pullback_indicator f h U)).symm.trans
        (φ.app_smul U _ x).symm
    rw [← e]
    exact Operator.ext (funext fun U => LinearMap.ext fun x =>
      congrArg (L'.app U) (cutOut_coe x).symm)

variable {V' W W' : ModuleSheaf S}

/-- Even functions move through both arguments of a bilinear map. -/
theorem Bilinear.app_smul_right_even (b : Bilinear V V' W) {U : Opens S.space} {a : S.functions U}
    (h : (S.functions U).parity a = a) (x : V.sections U) (y : V'.sections U) :
    b.app U x (a • y) = a • b.app U x y := by
  rw [b.app_smul_right, oddComponent, h, sub_self, smul_zero, zero_smul, add_zero, evenPart, h,
    ← two_smul ℝ a, inv_smul_smul₀ two_ne_zero]

theorem indicator_smul_left {V : ModuleSheaf S} (b : Bilinear (V.cut K) V' W) {U : Opens S.space}
    (x : (V.cut K).sections U) (y : V'.sections U) : indicator K U • b.app U x y = b.app U x y :=
  (b.app_smul_left U _ x y).symm.trans (congrArg (b.app U · y) (Subtype.ext x.2))

theorem indicator_smul_right {V' : ModuleSheaf S} (b : Bilinear V (V'.cut K) W) {U : Opens S.space}
    (x : V.sections U) (y : (V'.cut K).sections U) : indicator K U • b.app U x y = b.app U x y :=
  (b.app_smul_right_even (parity_indicator K U) x y).symm.trans
    (congrArg (b.app U x) (Subtype.ext y.2))

/-- A bilinear map, restricted to the part of its second argument over `K` and multiplied with the
function that is one on `J`. -/
def Bilinear.cutRight (b : Bilinear V V' W) (K : Clopens S.space) {J L : Clopens S.space}
    (h : J ≤ L) : Bilinear V (V'.cut K) (W.cut L) where
  app U := ((b.app U).compl₂ ((V'.cutIn K).app U)).compr₂ ((W.cutOut h).app U)
  continuous U := ((W.cutOut h).continuous U).comp ((b.continuous U).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  natural hU x y := (congrArg ((W.cutOut h).app _) (b.natural hU x y.1)).trans
    ((W.cutOut h).natural hU _)
  app_smul_left U a x y := (congrArg ((W.cutOut h).app U) (b.app_smul_left U a x y.1)).trans
    ((W.cutOut h).map_smul U a _)
  app_smul_right U a x y := (congrArg ((W.cutOut h).app U) (b.app_smul_right U a x y.1)).trans
    ((map_add _ _ _).trans
      (congrArg₂ (· + ·) ((W.cutOut h).map_smul U _ _) ((W.cutOut h).map_smul U _ _)))
  app_parity U x y := ((W.cutOut h).map_parity U _).symm.trans
    (congrArg ((W.cutOut h).app U) (b.app_parity U x y.1))

/-- The part of a bilinear map over `L`, on the parts of its arguments over `K` and `K'`. -/
def Bilinear.cut (b : Bilinear V V' W) (K K' L : Clopens S.space) :
    Bilinear (V.cut K) (V'.cut K') (W.cut L) where
  app U := ((b.cutRight K' le_rfl).app U).comp ((V.cutIn K).app U)
  continuous U := ((b.cutRight K' le_rfl).continuous U).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  natural h x y := (b.cutRight K' le_rfl).natural h x.1 y
  app_smul_left U a x y := (b.cutRight K' le_rfl).app_smul_left U a x.1 y
  app_smul_right U a x y := (b.cutRight K' le_rfl).app_smul_right U a x.1 y
  app_parity U x y := (b.cutRight K' le_rfl).app_parity U x.1 y

/-- A bilinear map on parts of its arguments, extended by zero. -/
def Bilinear.extend {K' : Clopens S.space} (b : Bilinear (V.cut K) (V'.cut K') W) :
    Bilinear V V' W where
  app U := (b.app U).compl₁₂ ((V.cutOut le_rfl).app U) ((V'.cutOut le_rfl).app U)
  continuous U := (b.continuous U).comp
    (((V.cutOut le_rfl).continuous U).prodMap ((V'.cutOut le_rfl).continuous U))
  natural h x y := (congrArg₂ (b.app _ · ·) ((V.cutOut le_rfl).natural h x)
    ((V'.cutOut le_rfl).natural h y)).trans (b.natural h _ _)
  app_smul_left U a x _ := (congrArg (b.app U · _) ((V.cutOut le_rfl).map_smul U a x)).trans
    (b.app_smul_left U a _ _)
  app_smul_right U a x _ := (congrArg (b.app U _) ((V'.cutOut le_rfl).map_smul U a _)).trans
    ((b.app_smul_right U a _ _).trans
      (congrArg (fun x => _ + _ • b.app U x _) ((V.cutOut le_rfl).map_parity U x).symm))
  app_parity U x y := (b.app_parity U _ _).trans (congrArg₂ (fun x y => b.app U x y)
    ((V.cutOut le_rfl).map_parity U x).symm ((V'.cutOut le_rfl).map_parity U y).symm)

theorem Bilinear.IsTensor.cut {b : Bilinear V V' W} (hb : b.IsTensor) (K K' : Clopens S.space) :
    (b.cut K K' (K ⊓ K')).IsTensor := by
  intro W' c
  obtain ⟨L, hL, hu⟩ := hb W' c.extend
  refine ⟨L.comp (W.cutIn (K ⊓ K')), fun U x y => ?_, fun L' hL' => ?_⟩
  · refine (L.map_smul U _ _).trans ((congrArg _ (hL U x.1 y.1)).trans ?_)
    refine (congrArg₂ (fun x y => indicator (K ⊓ K') U • c.app U x y) (cutOut_coe x)
      (cutOut_coe y)).trans ?_
    rw [← indicator_mul, mul_smul, indicator_smul_right, indicator_smul_left]
  · have e : L'.comp (W.cutOut le_rfl) = L := hu _ fun U x y => by
      refine Eq.trans ?_ (hL' U ((V.cutOut le_rfl).app U x) ((V'.cutOut le_rfl).app U y))
      refine congrArg (L'.app U) (Subtype.ext ?_)
      change indicator (K ⊓ K') U • b.app U x y =
        indicator (K ⊓ K') U • b.app U (indicator K U • x) (indicator K' U • y)
      rw [b.app_smul_left, b.app_smul_right_even (parity_indicator K' U), smul_smul, smul_smul,
        indicator_mul, indicator_mul, inf_assoc (K ⊓ K'), inf_idem]
    rw [← e]
    exact Operator.ext (funext fun U => LinearMap.ext fun x =>
      congrArg (L'.app U) (cutOut_coe x).symm)

end ModuleSheaf

end Supermanifold

end
