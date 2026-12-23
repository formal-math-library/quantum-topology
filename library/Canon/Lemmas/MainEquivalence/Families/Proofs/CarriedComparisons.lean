import Canon.Lemmas.MainEquivalence.Families.Proofs.AlongReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.CommutingPositions
import Canon.Lemmas.MainEquivalence.Families.Proofs.StartedComparisons

/-!
# Comparisons that are carried along universal arrows

An arrow over a map of tuples may have universal readings before all operations out of the second
tuple.  Then comparisons of its source with another object are carried to its target, for each arrow
of that object over the same map.

## Main definitions and results

* `SatakeTheory.MainEquivalence.RootTuple.before`: the positions that go to a given one.
* `SatakeTheory.MainEquivalence.ImagedReadings.Carries`: maps to readings that come from the target of
  an arrow.
* `SatakeTheory.MainEquivalence.Comparison.existsUnique_carried`: comparisons of the targets.
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Equations with maps between equal objects. -/
theorem comp_eq_iff_of_heq {C : Type*} [Category* C] {x y y' w w' : C} (hy : y = y') (hw : w = w')
    {r : x ⟶ y} {l : y ⟶ w} {m : y' ⟶ w'} (h : l ≍ m) {f : x ⟶ w} :
    r ≫ l = f ↔ (r ≫ eqToHom hy) ≫ m = f ≫ eqToHom hw := by
  subst hy hw
  obtain rfl := eq_of_heq h
  simp

namespace RootTuple

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {X t S : O} (g : X ⟶ t)
  {τ : t ⟶ S} {i : Fin (π.obj t).card} {s : Fin (π.obj S).card}
  (h : InfinityCat.positionMap π τ i = some s)

/-- **The positions that go to a given one**, before an operation by which it goes to the output. -/
def before : RootTuple (operationAt (g ≫ τ) s) where
  tuple := PartTuple.ofSet X {j | InfinityCat.positionMap π g j = some i}
  pre := 𝟙 X
  post := g ≫ τ
  fac := Category.id_comp _
  positionMap_eq j := (positionMap_comp π g τ _).trans ((congrArg (Option.bind · _)
    (PartTuple.position_mem_ofSet (s := {j | InfinityCat.positionMap π g j = some i}) j)).trans h)

/-- They go to the given position. -/
def ofBefore : before g h ⟶ single (toSecond (rfl : g ≫ τ = _) s ≫ toInputAt h) where
  map := PartTuple.homMk g fun _ hi => Option.bind_eq_none_iff.2 fun _ hj =>
    PartTuple.select_ofSet.2 fun h => PartTuple.select_ofSet.1 hi (hj.trans (congrArg some h))
  pre_map := (Category.id_comp g).trans (Category.comp_id g).symm
  map_post := congrArg (g ≫ ·) (Category.comp_id τ)

end RootTuple

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  (R₁ : ImagedReadings hlift hfac P₁) {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ y₁ : 𝒴₁} {x₂ y₂ : 𝒴₂} {X t S : O} {g : X ⟶ t}

namespace ImagedReadings

variable (R₂) in
/-- **Comparisons are carried along an arrow `a`** of the first family to an object `y₂` of the
second one, before an operation by which a position goes to the output: maps to the reading of `y₂`
there are inverse images of maps from the reading of the target of `a`. -/
def Carries (g : X ⟶ t) {τ : t ⟶ S} {i s} (h : InfinityCat.positionMap π τ i = some s)
    (a : x₁ ⟶ y₁) (y₂ : 𝒴₂) : Prop :=
  ∀ (hx : P₁.obj x₁ = X) (hy : P₁.obj y₁ = t) (ha : P₁.IsHomLift g a) (hy₂ : P₂.obj y₂ = t)
    (f : (R₁.read _).obj ⟨RootTuple.before g h, x₁, hx⟩ ⟶ (pullImaged (toSecond rfl s)).obj
      ((R₂.read _).obj ⟨RootTuple.single (toInputAt h), y₂, hy₂⟩)),
    (imagedIndex hlift hfac _).IsHomLift
        ((RootTuple.part _).map (RootTuple.ofBefore g h) ≫ 𝟙 _) f →
      ∃! n, (imagedIndex hlift hfac _).IsHomLift
          (𝟙 ((RootTuple.part _).obj (RootTuple.single (toInputAt h)))) n ∧
        ((R₁.read _).map (⟨RootTuple.ofBefore g h, a, ha⟩ :
          (⟨_, x₁, hx⟩ : BaseChange _ P₁) ⟶ ⟨_, y₁, hy⟩) ≫
            eqToHom (R₁.read_comp_single hy rfl)) ≫ (pullImaged (toSecond rfl s)).map n = f

variable {R₁}

omit [CharZero k] in
/-- Arrows with universal readings carry comparisons. -/
theorem ReadsUniversallyAlong.carries {τ : t ⟶ S} {i s}
    {h : InfinityCat.positionMap π τ i = some s} {a : x₁ ⟶ y₁}
    (H : R₁.ReadsUniversallyAlong (toSecond (rfl : g ≫ τ = _) s)
      (Y' := RootTuple.single (toInputAt h)) (RootTuple.ofBefore g h) a) :
    R₁.Carries R₂ g h a y₂ :=
  fun hx hy ha _ f hf => H hx hy ha f hf

omit [CharZero k] in
/-- Maps to the reading before an operation. -/
theorem Carries.existsUnique {τ : t ⟶ S} {i s} {h : InfinityCat.positionMap π τ i = some s}
    {a : x₁ ⟶ y₁} (H : R₁.Carries R₂ g h a y₂) {hx : P₁.obj x₁ = X} {hy : P₁.obj y₁ = t}
    {ha : P₁.IsHomLift g a} {hy₂ : P₂.obj y₂ = t}
    {f : (R₁.read _).obj ⟨RootTuple.before g h, x₁, hx⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.single (toSecond rfl s ≫ toInputAt h), y₂, hy₂⟩}
    (hf : (imagedIndex hlift hfac _).IsHomLift ((RootTuple.part _).map (RootTuple.ofBefore g h))
      f) : ∃! n : (R₁.read _).obj ⟨RootTuple.single (toInputAt h), y₁, hy⟩ ⟶
          (R₂.read _).obj ⟨RootTuple.single (toInputAt h), y₂, hy₂⟩,
        (imagedIndex hlift hfac _).IsHomLift
            (𝟙 ((RootTuple.part _).obj (RootTuple.single (toInputAt h)))) n ∧
          ∀ l, l ≍ (pullImaged (toSecond (rfl : g ≫ τ = _) s)).map n →
            (R₁.read _).map (⟨RootTuple.ofBefore g h, a, ha⟩ :
              (⟨_, x₁, hx⟩ : BaseChange _ P₁) ⟶ ⟨_, y₁, hy⟩) ≫ l = f := by
  have e₁ := R₁.read_comp_single hy (rfl : toSecond (rfl : g ≫ τ = _) s ≫ toInputAt h = _)
  have e₂ := R₂.read_comp_single hy₂ (rfl : toSecond (rfl : g ≫ τ = _) s ≫ toInputAt h = _)
  have hf' : (imagedIndex hlift hfac _).IsHomLift ((RootTuple.part _).map
      (RootTuple.ofBefore g h) ≫ 𝟙 _) (f ≫ eqToHom e₂) := by
    rw [Category.comp_id]
    infer_instance
  have key {n l} (hl : l ≍ (pullImaged (toSecond (rfl : g ≫ τ = _) s)).map n) :
      (R₁.read _).map (⟨RootTuple.ofBefore g h, a, ha⟩ :
          (⟨_, x₁, hx⟩ : BaseChange _ P₁) ⟶ ⟨_, y₁, hy⟩) ≫ l = f ↔
        ((R₁.read _).map (⟨RootTuple.ofBefore g h, a, ha⟩ :
          (⟨_, x₁, hx⟩ : BaseChange _ P₁) ⟶ ⟨_, y₁, hy⟩) ≫ eqToHom e₁) ≫
            (pullImaged (toSecond rfl s)).map n = f ≫ eqToHom e₂ :=
    comp_eq_iff_of_heq e₁ e₂ hl
  obtain ⟨n, ⟨hn, e⟩, u⟩ := H hx hy ha hy₂ _ hf'
  refine ⟨n, ⟨hn, fun l hl => (key hl).2 e⟩, fun n' ⟨hn', e'⟩ => u n' ⟨hn', ?_⟩⟩
  obtain ⟨l, hl, -⟩ := exists_heq_pullImaged (toSecond (rfl : g ≫ τ = _) s) e₁ e₂ hn'
  exact (key hl).1 (e' l hl)

end ImagedReadings

namespace Comparison

variable {R₁}

omit [CharZero k] in
/-- Equations between readings are carried along maps of operations. -/
theorem read_comp_eq_along {c : Comparison R₁ R₂ Z x₁ x₂} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂}
    {ρ σ : Operation π} (hρ : Z ρ) (hσ : Z σ) (v : ρ ⟶ σ) {i : Fin (π.obj t).card}
    {u : σ ⟶ Operation.identity t i} {Y : RootTuple σ} (f : Y ⟶ RootTuple.single u) {h₁ h₂ h₁' h₂'}
    (e₁ : P₁.IsHomLift ((RootTuple.operator σ).map f) a₁)
    (e₂ : P₂.IsHomLift ((RootTuple.operator σ).map f) a₂) {n}
    (h : (R₁.read σ).map (⟨f, a₁, e₁⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨_, y₁, h₁'⟩) ≫ n =
      c.app hσ Y h₁ h₂ ≫ (R₂.read σ).map
        (⟨f, a₂, e₂⟩ : (⟨Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨_, y₂, h₂'⟩)) {l}
    (hl : l ≍ (pullImaged v).map n) :
    (R₁.read ρ).map (⟨(RootTuple.along v).map f, a₁, e₁⟩ :
        (⟨(RootTuple.along v).obj Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶
          ⟨RootTuple.single (v ≫ u), y₁, h₁'⟩) ≫ l =
      c.app hρ ((RootTuple.along v).obj Y) h₁ h₂ ≫ (R₂.read ρ).map
        (⟨(RootTuple.along v).map f, a₂, e₂⟩ :
          (⟨(RootTuple.along v).obj Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶
            ⟨RootTuple.single (v ≫ u), y₂, h₂'⟩) := by
  have h' := congrArg (pullImaged v).map h
  rw [Functor.map_comp, Functor.map_comp] at h'
  refine eq_of_heq (HEq.trans ?_ ((heq_of_eq h').trans (HEq.symm ?_)))
  · exact heq_comp (Functor.congr_obj (R₁.moveBase_read v) ⟨Y, x₁, h₁⟩)
      (Functor.congr_obj (R₁.moveBase_read v) ⟨RootTuple.single u, y₁, h₁'⟩)
      (Functor.congr_obj (R₂.moveBase_read v) ⟨RootTuple.single u, y₂, h₂'⟩)
      (Functor.hcongr_hom (R₁.moveBase_read v)
        (⟨f, a₁, e₁⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨_, y₁, h₁'⟩)) hl
  · exact heq_comp (Functor.congr_obj (R₁.moveBase_read v) ⟨Y, x₁, h₁⟩)
      (Functor.congr_obj (R₂.moveBase_read v) ⟨Y, x₂, h₂⟩)
      (Functor.congr_obj (R₂.moveBase_read v) ⟨RootTuple.single u, y₂, h₂'⟩)
      (c.along hρ hσ v Y _ _)
      (Functor.hcongr_hom (R₂.moveBase_read v)
        (⟨f, a₂, e₂⟩ : (⟨Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶ ⟨_, y₂, h₂'⟩))

omit [CharZero k] in
/-- Equations between readings hold before selections. -/
theorem read_comp_eq_select {c : Comparison R₁ R₂ Z x₁ x₂} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂}
    {ρ : Operation π} (hρ : Z ρ) {i : Fin (π.obj t).card} {u u' : ρ ⟶ Operation.identity t i}
    (hu : u = u') {Y Y' : RootTuple ρ} (s : Y' ⟶ Y) {f : Y ⟶ RootTuple.single u}
    {f' : Y' ⟶ RootTuple.single u'} {k₁ k₂ h₁ h₂ h₁' h₂'}
    (i₁ : P₁.IsHomLift ((RootTuple.operator ρ).map s) (𝟙 x₁))
    {e₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁}
    {e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂} {n}
    (h : (R₁.read ρ).map (⟨f, a₁, e₁⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶
        ⟨RootTuple.single u, y₁, h₁'⟩) ≫ n =
      c.app hρ Y h₁ h₂ ≫ (R₂.read ρ).map (⟨f, a₂, e₂⟩ : (⟨Y, x₂, h₂⟩ : BaseChange _ P₂) ⟶
        ⟨RootTuple.single u, y₂, h₂'⟩)) {l} (hl : l ≍ n)
    (e₁' : P₁.IsHomLift ((RootTuple.operator ρ).map f') a₁)
    (e₂' : P₂.IsHomLift ((RootTuple.operator ρ).map f') a₂) :
    (R₁.read ρ).map (⟨f', a₁, e₁'⟩ : (⟨Y', x₁, k₁⟩ : BaseChange _ P₁) ⟶
        ⟨RootTuple.single u', y₁, h₁'⟩) ≫ l =
      c.app hρ Y' k₁ k₂ ≫ (R₂.read ρ).map
        (⟨f', a₂, e₂'⟩ : (⟨Y', x₂, k₂⟩ : BaseChange _ P₂) ⟶ ⟨RootTuple.single u', y₂, h₂'⟩) := by
  subst hu
  obtain rfl := eq_of_heq hl
  have i₂ : P₂.IsHomLift ((RootTuple.operator ρ).map s) (𝟙 x₂) := isHomLift_id i₁ c.obj_eq
  have hf : s ≫ f = f' := RootTuple.hom_ext <| by
    have h' : P₁.IsHomLift ((RootTuple.operator ρ).map s ≫ (RootTuple.operator ρ).map f)
      (𝟙 x₁ ≫ a₁) := inferInstance
    rw [Category.id_comp, ← Functor.map_comp] at h'
    exact (IsHomLift.fac P₁ _ a₁).trans (IsHomLift.fac P₁ _ a₁).symm
  exact ((congrArg (· ≫ _) (R₁.map_comp_map i₁ e₁ hf (Category.id_comp _) e₁').symm).trans
    (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (c.naturality hρ s k₁ k₂ h₁ h₂ i₁ i₂)).trans
        ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (R₂.map_comp_map i₂ e₂ hf (Category.id_comp _) e₂'))))))

omit [CharZero k] in
/-- Equations before an operation hold wherever they are read. -/
theorem read_comp_eq_of_before {c : Comparison R₁ R₂ Z x₁ x₂} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂}
    {τ : t ⟶ S} {i s} {h : InfinityCat.positionMap π τ i = some s} (hσ : Z (operationAt (g ≫ τ) s))
    (ha₁ : P₁.IsHomLift g a₁) (ha₂ : P₂.IsHomLift g a₂) {hx₁ : P₁.obj x₁ = X} {hx₂ : P₂.obj x₂ = X}
    {hy₁ : P₁.obj y₁ = t} {hy₂ : P₂.obj y₂ = t}
    {n : (R₁.read _).obj ⟨RootTuple.single (toInputAt h), y₁, hy₁⟩ ⟶
      (R₂.read _).obj ⟨RootTuple.single (toInputAt h), y₂, hy₂⟩}
    (hn : (imagedIndex hlift hfac _).IsHomLift
      (𝟙 ((RootTuple.part _).obj (RootTuple.single (toInputAt h)))) n)
    (H : ∀ l, l ≍ (pullImaged (toSecond (rfl : g ≫ τ = _) s)).map n →
      (R₁.read _).map (⟨RootTuple.ofBefore g h, a₁, ha₁⟩ :
          (⟨_, x₁, hx₁⟩ : BaseChange _ P₁) ⟶ ⟨_, y₁, hy₁⟩) ≫ l =
        c.app hσ (RootTuple.before g h) hx₁ hx₂ ≫ (R₂.read _).map
          (⟨RootTuple.ofBefore g h, a₂, ha₂⟩ : (⟨_, x₂, hx₂⟩ : BaseChange _ P₂) ⟶ ⟨_, y₂, hy₂⟩))
    {ρ : Operation π} (hρ : Z ρ) (v : ρ ⟶ operationAt (g ≫ τ) s) {u : ρ ⟶ Operation.identity t i}
    (hu : v ≫ toSecond rfl s ≫ toInputAt h = u) {Y : RootTuple ρ}
    (e : Y ⟶ (RootTuple.along v).obj (RootTuple.before g h)) {k₁ k₂}
    (i₁ : P₁.IsHomLift ((RootTuple.operator ρ).map e) (𝟙 x₁)) (f : Y ⟶ RootTuple.single u)
    (e₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁)
    (e₂ : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂) {l}
    (hl : l ≍ (pullImaged (v ≫ toSecond rfl s)).map n) :
    (R₁.read ρ).map (⟨f, a₁, e₁⟩ : (⟨Y, x₁, k₁⟩ : BaseChange _ P₁) ⟶
        ⟨RootTuple.single u, y₁, hy₁⟩) ≫ l =
      c.app hρ Y k₁ k₂ ≫ (R₂.read ρ).map
        (⟨f, a₂, e₂⟩ : (⟨Y, x₂, k₂⟩ : BaseChange _ P₂) ⟶ ⟨RootTuple.single u, y₂, hy₂⟩) := by
  obtain ⟨l₀, hl₀, hl₀'⟩ := exists_heq_pullImaged (toSecond (rfl : g ≫ τ = _) s)
    (R₁.read_comp_single hy₁ (rfl : toSecond (rfl : g ≫ τ = _) s ≫ toInputAt h = _))
    (R₂.read_comp_single hy₂ (rfl : toSecond (rfl : g ≫ τ = _) s ≫ toInputAt h = _)) hn
  obtain ⟨l₁, hl₁, -⟩ := exists_heq_pullImaged v (R₁.read_comp_single hy₁ rfl)
    (R₂.read_comp_single hy₂ rfl) hl₀'
  refine read_comp_eq_select hρ hu e i₁ (read_comp_eq_along hρ hσ v (RootTuple.ofBefore g h) ha₁ ha₂
    (H l₀ hl₀) hl₁) (hl.trans (HEq.trans ?_ hl₁.symm)) e₁ e₂
  exact (Functor.hcongr_hom (pullImaged_comp v (toSecond (rfl : g ≫ τ = _) s)) n).trans
    (map_heq (pullImaged v) (R₁.read_comp_single hy₁ rfl) (R₂.read_comp_single hy₂ rfl)
      hl₀).symm

variable (hZ : ∀ {S T T' : O} (τ : T ⟶ S) (τ' : T' ⟶ S) {s : Fin (π.obj S).card},
    Z (operationAt τ s) → Z (operationAt τ' s))

include hZ in
/-- **Comparisons are carried along an arrow with universal readings**, for each arrow of the second
family over the same map of tuples. -/
theorem existsUnique_carried (hR₁ : R₁.KeepsSelections) (hR₂ : R₂.KeepsSelections)
    {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} (ha₁ : P₁.IsHomLift g a₁) (ha₂ : P₂.IsHomLift g a₂)
    (H : ∀ {S : O} {τ : t ⟶ S} {i s} (h : InfinityCat.positionMap π τ i = some s),
      Z (operationAt τ s) → R₁.Carries R₂ g h a₁ y₂) (c : Comparison R₁ R₂ Z x₁ x₂) :
    ∃! d : Comparison R₁ R₂ Z y₁ y₂, c.Commutes d a₁ a₂ := by
  have hx₁ := IsHomLift.domain_eq P₁ g a₁
  have hy₁ := IsHomLift.codomain_eq P₁ g a₁
  have hx₂ := IsHomLift.domain_eq P₂ g a₂
  have hy₂ := IsHomLift.codomain_eq P₂ g a₂
  have hf {S : O} {τ : t ⟶ S} {i s} (h : InfinityCat.positionMap π τ i = some s)
      (hs : Z (operationAt (g ≫ τ) s)) : (imagedIndex hlift hfac _).IsHomLift
        ((RootTuple.part _).map (RootTuple.ofBefore g h)) (c.app hs (RootTuple.before g h) hx₁ hx₂ ≫
          (R₂.read _).map (⟨RootTuple.ofBefore g h, a₂, ha₂⟩ :
            (⟨_, x₂, hx₂⟩ : BaseChange _ P₂) ⟶ ⟨_, y₂, hy₂⟩)) := by
    have i₁ := c.isHomLift hs (RootTuple.before g h) hx₁ hx₂
    have i₂ : (imagedIndex hlift hfac _).IsHomLift ((RootTuple.part _).map (RootTuple.ofBefore g h))
        ((R₂.read _).map (⟨RootTuple.ofBefore g h, a₂, ha₂⟩ :
          (⟨_, x₂, hx₂⟩ : BaseChange _ P₂) ⟶ ⟨_, y₂, hy₂⟩)) :=
      isHomLift_of_comp_eq (R₂.read_index _) (⟨RootTuple.ofBefore g h, a₂, ha₂⟩ :
        (⟨_, x₂, hx₂⟩ : BaseChange _ P₂) ⟶ ⟨_, y₂, hy₂⟩)
    rw [← Category.id_comp ((RootTuple.part _).map (RootTuple.ofBefore g h))]
    exact @IsHomLift.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i₁ i₂
  have key {S : O} {τ : t ⟶ S} {i s} (h : InfinityCat.positionMap π τ i = some s)
      (hs : Z (operationAt τ s)) :=
    (H h hs).existsUnique (hy := hy₁) (ha := ha₁) (hf h (hZ τ (g ≫ τ) hs))
  choose m hm hu using @key
  have hp {S S' : O} {τ : t ⟶ S} {β : S ⟶ S'} {i s s'} (h : InfinityCat.positionMap π τ i = some s)
      (h' : InfinityCat.positionMap π β s = some s')
      (h'' : InfinityCat.positionMap π (τ ≫ β) i = some s') (hs : Z (operationAt τ s))
      (hs' : Z (operationAt (τ ≫ β) s')) :
      m h'' hs' ≍ (pullImaged (toFirst rfl h')).map (m h hs) := by
    obtain ⟨n, hn, hn'⟩ := exists_heq_pullImaged (toFirst rfl h')
      (R₁.read_comp_single hy₁ (toFirst_toInputAt rfl h h' h''))
      (R₂.read_comp_single hy₂ (toFirst_toInputAt rfl h h' h'')) (hm h hs).1
    refine (heq_of_eq (hu h'' hs' n ⟨hn', fun l hl => ?_⟩).symm).trans hn
    let v : operationAt (g ≫ τ ≫ β) s' ⟶ operationAt (g ≫ τ) s := toFirst (Category.assoc g τ β) h'
    refine read_comp_eq_of_before (hZ τ (g ≫ τ) hs) ha₁ ha₂ (hm h hs).1 (hm h hs).2
      (hZ (τ ≫ β) (g ≫ τ ≫ β) hs') v ?_ (Y := RootTuple.before g h'') ⟨𝟙 _, ?_, ?_⟩ ?_
      (RootTuple.ofBefore g h'') ha₁ ha₂ ?_
    · exact Operation.Hom.ext (Category.id_comp _)
        ((congrArg (· ≫ β) (Category.comp_id τ)).trans (Category.comp_id _).symm)
    · rfl
    · exact (Category.id_comp _).trans (Category.assoc _ _ _)
    · exact IsHomLift.id hx₁
    · have e : toSecond (rfl : g ≫ τ ≫ β = _) s' ≫ toFirst rfl h' = v ≫ toSecond rfl s :=
        Operation.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)
      refine (hl.trans (map_heq _ (R₁.read_comp_single hy₁ (toFirst_toInputAt rfl h h' h''))
        (R₂.read_comp_single hy₂ (toFirst_toInputAt rfl h h' h'')) hn)).trans ?_
      refine (Functor.hcongr_hom (pullImaged_comp (toSecond rfl s') (toFirst rfl h'))
        (m h hs)).symm.trans ?_
      rw [e]
  obtain ⟨d, hd, hd'⟩ := existsUnique_of_start hZ hR₁ hR₂ (fun h hs => m h hs)
    (fun h hs => (hm h hs).1) (fun h h' h'' hs hs' => hp h h' h'' hs hs')
  refine ⟨d, commutes_of_single hR₂ ha₁ ha₂ hy₁ hy₂ fun {ρ} hρ i u Y f k₁ k₂ e₁ e₂ => ?_,
    fun d' h' => hd' d' fun {S τ i s} h hs => hu h hs _ ⟨d'.isHomLift hs _ _ _, fun l hl => ?_⟩⟩
  · obtain rfl : X = Y.tuple.whole := hx₁.symm.trans k₁
    have hf : (RootTuple.operator ρ).map f = g :=
      (@IsHomLift.fac _ _ _ _ P₁ _ _ _ _ _ a₁ e₁).trans
        (@IsHomLift.fac _ _ _ _ P₁ _ _ _ _ g a₁ ha₁).symm
    have hpost : g ≫ u.post = Y.post := hf ▸ RootTuple.Hom.map_post f
    have hpre : Y.pre ≫ g = u.pre := hf ▸ RootTuple.Hom.pre_map f
    have hs : Z (operationAt u.post ρ.root) := hZ ρ.hom u.post hρ
    let v : ρ ⟶ operationAt (g ≫ u.post) ρ.root :=
      toSecond ((congrArg (Y.pre ≫ ·) hpost).trans Y.fac) ρ.root
    have hv : v ≫ toSecond rfl ρ.root = toStart u := Operation.Hom.ext hpre (Category.comp_id _)
    refine read_comp_eq_of_before (hZ u.post (g ≫ u.post) hs) ha₁ ha₂ (hm u.map_root hs).1
      (hm u.map_root hs).2 hρ v ?_ (Y := Y) ⟨PartTuple.homMk (𝟙 _) fun j hj => ?_, rfl, ?_⟩ ?_ f
      e₁ e₂ ?_
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hv).trans (toStart_toInputAt u))
    · let l : Fin (RootTuple.single u).tuple.part.card :=
        ⟨0, (PartTuple.card_ofSet_singleton i).symm ▸ Nat.one_pos⟩
      have hl : (RootTuple.single u).tuple.position l = i :=
        PartTuple.position_mem_ofSet (s := {i}) l
      exact (congrArg (Option.bind · _) (congrFun (positionMap_id π Y.tuple.whole) j)).trans
        (PartTuple.select_ofSet.2 fun h => PartTuple.positionMap_ne (RootTuple.Hom.map f) hj l
          ((congrArg (InfinityCat.positionMap π · j) hf).trans (h.trans (congrArg some hl.symm))))
    · exact (Category.id_comp _).trans ((Category.comp_id _).trans hpost)
    · exact IsHomLift.id k₁
    · rw [hv, ← hd u.map_root hs]
      exact HEq.trans (congr_arg_heq (fun v : ρ ⟶ Operation.identity t i =>
        d.app hρ (RootTuple.single v) hy₁ hy₂) (toStart_toInputAt u).symm)
        (d.along hρ hs (toStart u) (RootTuple.single (toInputAt u.map_root)) hy₁ hy₂)
  · obtain rfl := eq_of_heq (hl.trans (d'.along (hZ τ (g ≫ τ) hs) hs (toSecond rfl s)
      (RootTuple.single (toInputAt h)) hy₁ hy₂).symm)
    exact h'.map_comp_app (hZ τ (g ≫ τ) hs) (RootTuple.ofBefore g h) hx₁ hx₂ hy₁ hy₂ ha₁ ha₂

end Comparison

end SatakeTheory.MainEquivalence

end
