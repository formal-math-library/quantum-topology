import Canon.Lemmas.RefinedNotions.HarmonicSpinors.Dual
import Canon.Lemmas.RefinedNotions.HarmonicSpinors.FrameLaw

/-!
# The twist of degree `-1` and harmonic spinors

## Main definitions

* `RefinedNotions.HarmonicSpinor.det`: the determinant of harmonic spinors in a frame.

## Main results

* `RefinedNotions.exists_equiv_topForms`: the sections of the twist `T^{-1}` are the alternating forms
  of top degree on the harmonic spinors.
-/

open TopologicalSpace

noncomputable section

universe u

namespace RefinedNotions

open Supermanifold OddFamily
open SuperCommAlgebra (OddIsometry)

variable {S T T' : Supermanifold.{u}} {Y : OddFamily S} {U V : Opens S.space} {k k' : ℕ}

/-- The fibres of a family have as many points as its frames have members. -/
theorem ncard_fibre (φ : Y.Frame T k) (t : T.space) :
    (Y.proj.toContinuousMap ⁻¹' {φ.base.toContinuousMap t}).ncard = k := by
  have hp (i) : Y.proj.toContinuousMap ((φ.map i).map.toContinuousMap t) =
      φ.base.toContinuousMap t :=
    congrArg (fun k : Hom (oddLine T) S => k.toContinuousMap t) (φ.map i).proj_comp
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective (β :=
    ↥(Y.proj.toContinuousMap ⁻¹' {φ.base.toContinuousMap t}))
      (fun i : Fin k => ⟨(φ.map i).map.toContinuousMap t, hp i⟩) ⟨fun i j h =>
        (φ.2 t _ (hp j)).unique (congrArg Subtype.val h) rfl, fun ⟨y, hy⟩ =>
          (φ.2 t y hy).exists.imp fun _ h => Subtype.ext h⟩), Nat.card_fin]

/-- The values on the frames with `k` members. -/
inductive CardValue (c : ∀ {T : Supermanifold.{u}} (φ : Y.Frame T k), φ.IsOver U → T.functions ⊤) :
    ∀ {T : Supermanifold.{u}} {k' : ℕ}, Y.Frame T k' → T.functions ⊤ → Prop
  | mk {T : Supermanifold.{u}} (φ : Y.Frame T k) (h : φ.IsOver U) : CardValue c φ (c φ h)

section

variable (hY : IsProperMap Y.proj.toContinuousMap)
  (hk : ∀ s ∈ U, (Y.proj.toContinuousMap ⁻¹' {s}).ncard = k)

include hk in
theorem card_eq_of_ncard (φ : Y.Frame T k') (h : φ.IsOver U) (t : T.space) : k' = k :=
  (ncard_fibre φ t).symm.trans (hk _ (h trivial))

include hY hk in
/-- Functions on an open set over which the fibres have `k` points are determined by their pullbacks
to the frames with `k` members. -/
theorem eq_of_pullTo_eq_of_card {a b : S.functions U} (h : ∀ {T : Supermanifold.{u}}
    (φ : Y.Frame T k) (hφ : φ.IsOver U), φ.base.pullTo hφ a = φ.base.pullTo hφ b) : a = b :=
  eq_of_pullTo_eq hY fun {T k'} φ hφ => eq_of_onGlobal_incl fun t => by
    obtain rfl := card_eq_of_ncard hk φ hφ t
    exact ⟨⊤, trivial, congrArg _ (h φ hφ)⟩

include hY hk in
/-- A function on an open set over which the fibres have `k` points can be given by its pullbacks to
the frames with `k` members. -/
theorem exists_function
    (c : ∀ {T : Supermanifold.{u}} (φ : Y.Frame T k), φ.IsOver U → T.functions ⊤)
    (hc : ∀ {T T' : Supermanifold.{u}} {φ : Y.Frame T k} {φ' : Y.Frame T' k} {r : Hom T' T}
      {σ : Equiv.Perm (Fin k)} {g : Fin k → OddIsometry (T'.functions ⊤)},
        Frame.IsChange φ φ' r σ g → ∀ h h', c φ' h' = r.onGlobal (c φ h)) :
    ∃ a : S.functions U, ∀ {T : Supermanifold.{u}} (φ : Y.Frame T k) (h : φ.IsOver U),
      φ.base.pullTo h a = c φ h := by
  obtain ⟨s, hs⟩ := TwistSection.exists_of_local (Y := Y) (U := U) (n := 0) (CardValue c)
    (fun {_ _ _ _ _} => by rintro ⟨_, _⟩ ⟨_, _⟩; rfl)
    (by
      rintro _ _ _ _ φ' f σ g _ h ⟨φ, hφ⟩
      have h' : φ'.IsOver U := fun t _ => h.1 ▸ hφ (x := f.toContinuousMap t) trivial
      rw [twistFactor_of_even Even.zero, one_mul, ← hc h hφ h']
      exact .mk φ' h')
    fun {T k'} φ h t => by
      obtain rfl := card_eq_of_ncard hk φ h t
      have h' : (φ.comp (T.incl ⊤)).IsOver U := fun t _ => h (x := t.1) trivial
      exact ⟨⊤, trivial, _, .mk _ h'⟩
  obtain ⟨a, ha⟩ := (TwistSection.bijective_ofFunction (n := 0) Even.zero hY).2 s
  exact ⟨a, fun φ h =>
    (congrArg (fun s : Y.TwistSection 0 U => s.coeff φ h) ha).trans (hs h (.mk φ h))⟩

end

namespace HarmonicSpinor

/-- The values of a harmonic spinor in the members of a frame. -/
def coords (φ : Y.Frame T k) (h : φ.IsOver U) (ψ : HarmonicSpinor Y U) :
    Fin k → evenElements (T.functions ⊤) :=
  fun j => ψ.coeff (φ.map j) h

/-- The determinant of harmonic spinors in a frame. -/
def det (φ : Y.Frame T k) (h : φ.IsOver U) (ψ : Fin k → HarmonicSpinor Y U) :
    evenElements (T.functions ⊤) :=
  Matrix.detRowAlternating fun i => coords φ h (ψ i)

theorem coords_add (φ : Y.Frame T k) (h : φ.IsOver U) (ψ ψ' : HarmonicSpinor Y U) :
    coords φ h (ψ + ψ') = coords φ h ψ + coords φ h ψ' :=
  rfl

theorem coords_smul (φ : Y.Frame T k) (h : φ.IsOver U) (a : evenElements (S.functions U))
    (ψ : HarmonicSpinor Y U) :
    coords φ h (a • ψ) = onEven (φ.base.pullTo h) a • coords φ h ψ :=
  rfl

theorem det_update (φ : Y.Frame T k) (h : φ.IsOver U) (ψ : Fin k → HarmonicSpinor Y U) (i : Fin k)
    (x : HarmonicSpinor Y U) : det φ h (Function.update ψ i x) =
      Matrix.detRowAlternating (Function.update (fun i => coords φ h (ψ i)) i (coords φ h x)) :=
  congrArg _ (funext fun j => Function.apply_update (fun _ => coords φ h) ψ i x j)

theorem det_comp (φ : Y.Frame T k) (r : Hom T' T) (h : φ.IsOver U) (h' : (φ.comp r).IsOver U)
    (ψ : Fin k → HarmonicSpinor Y U) :
    (det (φ.comp r) h' ψ : T'.functions ⊤) = r.onGlobal (det φ h ψ) := by
  refine (det_of_isChange (Frame.isChange_comp φ r) h h' ψ).trans ?_
  rw [twistFactor_one, one_mul]
  rfl

end HarmonicSpinor

open HarmonicSpinor

theorem commute_twistFactor {A : SuperCommAlgebra.{u}} (σ : Equiv.Perm (Fin k))
    (g : Fin k → OddIsometry A) (a : A) : Commute (twistFactor 1 σ g) a :=
  ((Int.cast_commute _ _).mul_left (.list_prod_left _ _ fun b hb => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
    exact A.even_comm _ a (g i).parity_sign)).pow_left _

theorem twistFactor_mul_self {A : SuperCommAlgebra.{u}} (σ : Equiv.Perm (Fin k))
    (g : Fin k → OddIsometry A) : twistFactor 1 σ g * twistFactor 1 σ g = 1 :=
  (congrArg₂ (· * ·) (pow_one _) (pow_one _)).trans
    ((pow_two _).symm.trans (twistFactor_of_even (n := 2) even_two σ g))

section

variable (hY : IsProperMap Y.proj.toContinuousMap)
  (hk : ∀ s ∈ U, (Y.proj.toContinuousMap ⁻¹' {s}).ncard = k)

include hY hk in
theorem exists_form (s : Y.TwistSection (-1) U) (ψ : Fin k → HarmonicSpinor Y U) :
    ∃ a : S.functions U, ∀ {T : Supermanifold.{u}} (φ : Y.Frame T k) (h : φ.IsOver U),
      φ.base.pullTo h a = s.coeff φ h * det φ h ψ :=
  exists_function hY hk (fun φ h => s.coeff φ h * det φ h ψ)
    fun {T T' φ φ' r σ g} hc h h' => by
      rw [s.coeff_of_isChange hc h h',
        show (det φ' h' ψ : T'.functions ⊤) = _ from det_of_isChange hc h h' ψ]
      refine ((commute_twistFactor σ g _).symm.mul_mul_mul_comm _ _).trans ?_
      exact (congrArg (· * _) (twistFactor_mul_self σ g)).trans
        ((one_mul _).trans (map_mul r.onGlobal.toAlgHom _ _).symm)

/-- The function that a section of the twist assigns to harmonic spinors. -/
def formValue (s : Y.TwistSection (-1) U) (ψ : Fin k → HarmonicSpinor Y U) : S.functions U :=
  (exists_form hY hk s ψ).choose

theorem pullTo_formValue (s : Y.TwistSection (-1) U) (ψ : Fin k → HarmonicSpinor Y U)
    (φ : Y.Frame T k) (h : φ.IsOver U) :
    φ.base.pullTo h (formValue hY hk s ψ) = s.coeff φ h * det φ h ψ :=
  (exists_form hY hk s ψ).choose_spec φ h

/-- The alternating form that belongs to a section of the twist. -/
def toForm (s : Y.TwistSection (-1) U) :
    HarmonicSpinor Y U [⋀^Fin k]→ₗ[evenElements (S.functions U)] S.functions U where
  toFun := formValue hY hk s
  map_update_add' {inst} ψ i x y := by
    obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
    refine eq_of_pullTo_eq_of_card hY hk fun φ h => ?_
    refine (pullTo_formValue hY hk s _ φ h).trans (Eq.trans ?_
      (map_add (φ.base.pullTo h).toAlgHom _ _).symm)
    refine Eq.trans ?_ (congrArg₂ (· + ·) (pullTo_formValue hY hk s _ φ h)
      (pullTo_formValue hY hk s _ φ h)).symm
    rw [← mul_add, det_update, det_update, det_update, coords_add, AlternatingMap.map_update_add]
    rfl
  map_update_smul' {inst} ψ i a x := by
    obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
    refine eq_of_pullTo_eq_of_card hY hk fun φ h => ?_
    refine (pullTo_formValue hY hk s _ φ h).trans (Eq.trans ?_
      (map_mul (φ.base.pullTo h).toAlgHom _ _).symm)
    refine Eq.trans ?_ (congrArg (_ * ·) (pullTo_formValue hY hk s _ φ h)).symm
    rw [det_update, det_update, coords_smul, AlternatingMap.map_update_smul]
    exact Commute.left_comm (SuperCommAlgebra.even_comm _ _ _ (onEven (φ.base.pullTo h) a).2).symm _
  map_eq_zero_of_eq' ψ i j h hij := by
    refine eq_of_pullTo_eq_of_card hY hk fun φ hφ => ?_
    refine (pullTo_formValue hY hk s _ φ hφ).trans (Eq.trans ?_
      (map_zero (φ.base.pullTo hφ).toAlgHom).symm)
    have : det φ hφ ψ = 0 :=
      AlternatingMap.map_eq_zero_of_eq _ _ (congrArg (coords φ hφ) h) hij
    rw [this]
    exact mul_zero _

theorem pullTo_toForm (s : Y.TwistSection (-1) U) (ψ : Fin k → HarmonicSpinor Y U)
    (φ : Y.Frame T k) (h : φ.IsOver U) :
    φ.base.pullTo h (toForm hY hk s ψ) = s.coeff φ h * det φ h ψ :=
  pullTo_formValue hY hk s ψ φ h

/-- Near each point there are harmonic spinors whose determinant in the frame is invertible, and
which generate the others. -/
theorem exists_generators (hY : IsProperMap Y.proj.toContinuousMap) (φ : Y.Frame T k)
    (h : φ.IsOver U) (t : T.space) :
    ∃ (O : Opens T.space) (hO : (φ.comp (T.incl O)).IsOver U) (ω : Fin k → HarmonicSpinor Y U)
      (χ : evenElements (S.functions U)), t ∈ O ∧
        onEven ((φ.comp (T.incl O)).base.pullTo hO) χ = 1 ∧
        det (φ.comp (T.incl O)) hO ω * det (φ.comp (T.incl O)) hO ω = 1 ∧
        ∀ ψ : HarmonicSpinor Y U, ∃ c : Fin k → evenElements (S.functions U),
          χ • ψ = ∑ j, c j • ω j := by
  obtain ⟨V, hV, k', φ', hφ', ω, χ, hx, hb, hχ, hω, hc⟩ := exists_dual hY (h (x := t) trivial)
  let W := Opens.comap φ.base.toContinuousMap V
  let r : Hom (T.sub W) (S.sub V) := (φ.base.comp (T.incl W)).lift fun x => x.2
  have hr : φ.base.comp (T.incl W) = φ'.base.comp r := hb ▸ (incl_comp_lift _ _).symm
  obtain rfl : k = k' := φ'.card_eq (φ.comp (T.incl W)) hr ⟨t, hx⟩
  obtain ⟨O, j, σ, g, ht, hj, hg⟩ := φ'.exists_change_incl φ hr ⟨t, hx⟩
  have hO : (φ.comp (T.incl O)).IsOver U := fun t _ => h (x := t.1) trivial
  refine ⟨O, hO, ω, χ, ht, Subtype.ext ?_, Subtype.ext ?_, hc⟩
  · have hOV : ⊤ ≤ Opens.comap (φ.comp (T.incl O)).base.toContinuousMap V := fun t _ => by
      rw [hg.1, hb]
      exact ((r.comp j).toContinuousMap t).2
    have e := congrArg (fun f : SuperCommAlgebra.Hom _ _ => f χ.1)
      (Hom.pullTo_comp_restrict (φ.comp (T.incl O)).base hOV hV)
    exact e.symm.trans ((congrArg _ hχ).trans (map_one (Hom.pullTo _ hOV).toAlgHom))
  · have e : det φ' hφ' ω = 1 := (congrArg Matrix.det (Matrix.ext hω)).trans Matrix.det_one
    have e₁ := det_of_isChange hg hφ' hO ω
    have e₂ : (det (φ.comp (T.incl O)) hO ω : (T.sub O).functions ⊤) = twistFactor 1 σ g :=
      e₁.trans ((congrArg (fun a : evenElements _ => _ * (r.comp j).onGlobal a) e).trans
        ((congrArg _ (map_one (r.comp j).onGlobal.toAlgHom)).trans (mul_one _)))
    exact (congrArg₂ (· * ·) e₂ e₂).trans (twistFactor_mul_self σ g)

/-- The value of an alternating map on combinations of vectors. -/
theorem map_sum_smul {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : M [⋀^Fin k]→ₗ[R] N) (c : Fin k → Fin k → R) (ω : Fin k → M) :
    f (fun i => ∑ j, c i j • ω j) = Matrix.detRowAlternating c • f ω := by
  have h : f.compLinearMap (Fintype.linearCombination R ω) =
      (LinearMap.toSpanSingleton R N (f ω)).compAlternatingMap Matrix.detRowAlternating := by
    refine (Pi.basisFun R (Fin k)).ext_alternating fun v hv => ?_
    let σ : Equiv.Perm (Fin k) := .ofBijective v (Finite.injective_iff_bijective.1 hv)
    have e : Matrix.detRowAlternating (fun i => Pi.basisFun R (Fin k) i) = (1 : R) := by
      refine (congrArg Matrix.det (Matrix.ext fun i j => ?_)).trans Matrix.det_one
      rw [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
      simp only [eq_comm]
    have e₁ : Matrix.detRowAlternating (fun i => Pi.basisFun R (Fin k) (v i)) =
        Equiv.Perm.sign σ • (1 : R) :=
      (AlternatingMap.map_perm _ (fun i => Pi.basisFun R (Fin k) i) σ).trans (congrArg _ e)
    have e₂ : f (fun i => ω (v i)) = Equiv.Perm.sign σ • f ω := f.map_perm ω σ
    have e₃ : f (fun i => Fintype.linearCombination R ω (Pi.basisFun R (Fin k) (v i))) =
        f fun i => ω (v i) :=
      congrArg f (funext fun i => by
        rw [Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul])
    refine (e₃.trans e₂).trans (Eq.trans ?_ (congrArg (· • f ω) e₁).symm)
    rw [smul_assoc, one_smul]
  exact congrArg (fun g => g c) h

/-- In a frame over which harmonic spinors generate the others, their determinant gives the value of
every alternating form. -/
theorem pullTo_mul_det (α : HarmonicSpinor Y U [⋀^Fin k]→ₗ[evenElements (S.functions U)]
    S.functions U) (φ : Y.Frame T k) (h : φ.IsOver U) {ω : Fin k → HarmonicSpinor Y U}
    {χ : evenElements (S.functions U)} (hχ : onEven (φ.base.pullTo h) χ = 1)
    (hω : det φ h ω * det φ h ω = 1) (hc : ∀ ψ : HarmonicSpinor Y U,
      ∃ c : Fin k → evenElements (S.functions U), χ • ψ = ∑ j, c j • ω j)
    (ψ : Fin k → HarmonicSpinor Y U) :
    φ.base.pullTo h (α ψ) = φ.base.pullTo h (α ω) * det φ h ω * det φ h ψ := by
  choose c hc using fun i => hc (ψ i)
  have e₁ : χ ^ k • α ψ = Matrix.detRowAlternating c • α ω := by
    refine Eq.trans ?_ (map_sum_smul α c ω)
    rw [← funext hc]
    refine Eq.trans ?_ (α.toMultilinearMap.map_smul_univ (fun _ => χ) ψ).symm
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  have e (i) : coords φ h (ψ i) = ∑ j, onEven (φ.base.pullTo h) (c i j) • coords φ h (ω j) := by
    have := congrArg (coords φ h) (hc i)
    rw [coords_smul, hχ, one_smul] at this
    exact this.trans (map_sum (AddMonoidHom.mk' (coords φ h) (coords_add φ h)) _ _)
  have e₂ : det φ h ψ = onEven (φ.base.pullTo h) (Matrix.detRowAlternating c) * det φ h ω :=
    (congrArg _ (funext e)).trans ((map_sum_smul _ _ _).trans
      (congrArg (· * _) (RingHom.map_det (onEven (φ.base.pullTo h)) (Matrix.of c)).symm))
  have e₃ : φ.base.pullTo h (α ψ) =
      onEven (φ.base.pullTo h) (Matrix.detRowAlternating c) * φ.base.pullTo h (α ω) := by
    refine Eq.trans ?_ ((congrArg (φ.base.pullTo h) e₁).trans
      (map_mul (φ.base.pullTo h).toAlgHom _ _))
    refine Eq.symm ((map_mul (φ.base.pullTo h).toAlgHom _ _).trans ?_)
    have : onEven (φ.base.pullTo h) (χ ^ k) = 1 := by rw [map_pow, hχ, one_pow]
    exact (congrArg (fun a : evenElements _ => a.1 * _) this).trans (one_mul _)
  rw [e₃, e₂, SuperCommAlgebra.even_comm _ _ _ (onEven (φ.base.pullTo h) _).2, mul_assoc]
  refine congrArg (_ * ·) (congrArg Subtype.val (Eq.symm ?_ :
    onEven (φ.base.pullTo h) (Matrix.detRowAlternating c) = det φ h ω * (_ * det φ h ω)))
  rw [mul_left_comm, hω, mul_one]

/-- The value of the section with the form `α` in a frame. -/
inductive FormValue (α : HarmonicSpinor Y U [⋀^Fin k]→ₗ[evenElements (S.functions U)]
    S.functions U) : ∀ {T : Supermanifold.{u}} {k' : ℕ}, Y.Frame T k' → T.functions ⊤ → Prop
  | mk {T : Supermanifold.{u}} {φ : Y.Frame T k} {b : T.functions ⊤} (h : φ.IsOver U)
      (hb : ∀ ψ, φ.base.pullTo h (α ψ) = b * det φ h ψ) : FormValue α φ b

theorem bijective_toForm (hY : IsProperMap Y.proj.toContinuousMap)
    (hk : ∀ s ∈ U, (Y.proj.toContinuousMap ⁻¹' {s}).ncard = k) :
    Function.Bijective (toForm hY hk : Y.TwistSection (-1) U → _) := by
  refine ⟨fun s s' e => TwistSection.ext_of_frames fun x hx => ?_, fun α => ?_⟩
  · obtain ⟨V, hV, k', φ, hφ, ω, χ, hxV, hb, hχ, hω, hc⟩ := exists_dual hY hx
    obtain rfl := card_eq_of_ncard hk φ hφ ⟨x, hxV⟩
    have e' : det φ hφ ω = 1 := (congrArg Matrix.det (Matrix.ext hω)).trans Matrix.det_one
    have key (s : Y.TwistSection (-1) U) : φ.base.pullTo hφ (toForm hY hk s ω) = s.coeff φ hφ :=
      (pullTo_toForm hY hk s ω φ hφ).trans ((congrArg (fun a : evenElements _ => _ * a.1)
        e').trans (mul_one _))
    exact ⟨V, _, φ, hφ, hxV, hb, (key s).symm.trans ((congrArg (fun f => φ.base.pullTo hφ (f ω))
      e).trans (key s'))⟩
  · obtain ⟨s, hs⟩ := TwistSection.exists_of_local (Y := Y) (U := U) (n := -1) (FormValue α)
      (by
        rintro T _ _ b b' ⟨h, hb⟩ ⟨h', hb'⟩
        rename_i φ
        refine eq_of_onGlobal_incl fun t => ?_
        obtain ⟨O, hO, ω, χ, ht, hχ, hω, hc⟩ := exists_generators hY φ h t
        refine ⟨O, ht, ?_⟩
        have e := congrArg (T.incl O).onGlobal ((hb ω).symm.trans (hb' ω))
        have e₁ (b : T.functions ⊤) : (T.incl O).onGlobal (b * det φ h ω) =
            (T.incl O).onGlobal b * det (φ.comp (T.incl O)) hO ω :=
          (map_mul (T.incl O).onGlobal.toAlgHom _ _).trans
            (congrArg _ (det_comp φ (T.incl O) h hO ω).symm)
        rw [e₁, e₁] at e
        have e₂ := congrArg (· * (det (φ.comp (T.incl O)) hO ω).1) e
        simp only [mul_assoc] at e₂
        exact (mul_one _).symm.trans ((congrArg (fun a : evenElements _ => _ * a.1) hω.symm).trans
          (e₂.trans ((congrArg (fun a : evenElements _ => _ * a.1) hω).trans (mul_one _)))))
      (by
        rintro T T' _ φ φ' f σ g b hg ⟨h, hb⟩
        have h' : φ'.IsOver U := fun t _ => hg.1 ▸ h (x := f.toContinuousMap t) trivial
        refine .mk h' fun ψ => ?_
        rw [TwistSection.pullTo_eq hg.1 h h', hb ψ,
          show (det φ' h' ψ : T'.functions ⊤) = _ from det_of_isChange hg h h' ψ]
        refine Eq.symm (((commute_twistFactor σ g _).symm.mul_mul_mul_comm _ _).trans ?_)
        exact (congrArg (· * _) (twistFactor_mul_self σ g)).trans
          ((one_mul _).trans (map_mul f.onGlobal.toAlgHom _ _).symm))
      fun {T k'} φ h t => by
        obtain rfl := card_eq_of_ncard hk φ h t
        obtain ⟨O, hO, ω, χ, ht, hχ, hω, hc⟩ := exists_generators hY φ h t
        exact ⟨O, ht, _, .mk hO (pullTo_mul_det α _ hO hχ hω hc)⟩
    refine ⟨s, AlternatingMap.ext fun ψ => eq_of_pullTo_eq_of_card hY hk fun {T} φ h =>
      eq_of_onGlobal_incl fun t => ?_⟩
    obtain ⟨O, hO, ω, χ, ht, hχ, hω, hc⟩ := exists_generators hY φ h t
    refine ⟨O, ht, ?_⟩
    have hp (a : S.functions U) : (φ.comp (T.incl O)).base.pullTo hO a =
        (T.incl O).onGlobal (φ.base.pullTo h a) := TwistSection.pullTo_eq rfl h hO a
    rw [← hp, ← hp, pullTo_toForm, hs hO (.mk hO (pullTo_mul_det α _ hO hχ hω hc)),
      ← pullTo_mul_det α _ hO hχ hω hc]

/-- **The twist `T^{-1}`.**  Let the fibres over the open set `U` have `k` points.  Then the sections
of `T^{-1}` over `U` are the alternating forms of degree `k` on the harmonic spinors over `U`: the
value of the form at harmonic spinors is in each frame the coefficient of the section times their
determinant. -/
theorem exists_equiv_topForms (hY : IsProperMap Y.proj.toContinuousMap)
    (hk : ∀ s ∈ U, (Y.proj.toContinuousMap ⁻¹' {s}).ncard = k) :
    ∃ e : Y.TwistSection (-1) U ≃ₗ[S.functions U]
        HarmonicSpinor Y U [⋀^Fin k]→ₗ[evenElements (S.functions U)] S.functions U,
      ∀ (s : Y.TwistSection (-1) U) (ψ : Fin k → HarmonicSpinor Y U) {T : Supermanifold.{u}}
        (φ : Y.Frame T k) (h : φ.IsOver U), φ.base.pullTo h (e s ψ) =
          s.coeff φ h * (Matrix.of fun i j => (ψ i).coeff (φ.map j) h).det :=
  ⟨.ofBijective
    { toFun := toForm hY hk
      map_add' := fun s s' => AlternatingMap.ext fun ψ =>
        eq_of_pullTo_eq_of_card hY hk fun φ h => by
          refine (pullTo_toForm hY hk _ ψ φ h).trans ((add_mul _ _ _).trans (Eq.trans ?_
            (map_add (φ.base.pullTo h).toAlgHom _ _).symm))
          exact (congrArg₂ (· + ·) (pullTo_toForm hY hk s ψ φ h)
            (pullTo_toForm hY hk s' ψ φ h)).symm
      map_smul' := fun a s => AlternatingMap.ext fun ψ =>
        eq_of_pullTo_eq_of_card hY hk fun φ h => by
          refine (pullTo_toForm hY hk _ ψ φ h).trans ((mul_assoc _ _ _).trans (Eq.trans ?_
            (map_mul (φ.base.pullTo h).toAlgHom _ _).symm))
          exact congrArg (_ * ·) (pullTo_toForm hY hk s ψ φ h).symm } (bijective_toForm hY hk),
    fun s ψ _ φ h => pullTo_toForm hY hk s ψ φ h⟩

end

end RefinedNotions

end
