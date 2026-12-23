import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedPullbacks
import Canon.Lemmas.MainEquivalence.Families.Proofs.SinglePositions
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ArrowValues

/-!
# Comparisons at the operations out of a tuple

An operation that factors through a tuple is an operation out of the tuple after a map to it.  So
comparisons of two objects over the tuple are given by their maps at the operations out of it.

## Main results

* `SatakeTheory.MainEquivalence.toStart`: operations over the identities of a tuple are operations out
  of it after a map.
* `SatakeTheory.MainEquivalence.Comparison.existsUnique_of_start`: comparisons are given by the
  operations out of their tuple.
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ y₁ : 𝒴₁} {x₂ y₂ : 𝒴₂} {t : O}

/-- An operation over the identity of a tuple, as an operation out of the tuple. -/
@[reducible]
def toStart {ρ : Operation π} {i : Fin (π.obj t).card} (u : ρ ⟶ Operation.identity t i) :
    ρ ⟶ operationAt u.post ρ.root :=
  toSecond ((congrArg (u.pre ≫ ·) (Category.id_comp u.post)).symm.trans u.fac) ρ.root

theorem toStart_toInputAt {ρ : Operation π} {i : Fin (π.obj t).card}
    (u : ρ ⟶ Operation.identity t i) : toStart u ≫ toInputAt u.map_root = u :=
  Operation.Hom.ext (Category.comp_id _) (Category.comp_id _)

omit [CharZero k] in
/-- Readings at a single position are inverse images of each other. -/
theorem ImagedReadings.read_comp_single (h₁ : P₁.obj y₁ = t) {ρ σ : Operation π}
    {i : Fin (π.obj t).card} {v : ρ ⟶ σ} {u : σ ⟶ Operation.identity t i}
    {w : ρ ⟶ Operation.identity t i} (e : v ≫ u = w) :
    (R₁.read ρ).obj ⟨RootTuple.single w, y₁, h₁⟩ =
      (pullImaged v).obj ((R₁.read σ).obj ⟨RootTuple.single u, y₁, h₁⟩) := by
  subst e
  exact Functor.congr_obj (R₁.moveBase_read v) ⟨RootTuple.single u, y₁, h₁⟩

namespace Comparison

variable (hZ : ∀ {S T T' : O} (τ : T ⟶ S) (τ' : T' ⟶ S) {s : Fin (π.obj S).card},
    Z (operationAt τ s) → Z (operationAt τ' s)) {h₁ : P₁.obj y₁ = t} {h₂ : P₂.obj y₂ = t}

include hZ in
/-- **Comparisons are given by the operations out of their tuple.** -/
theorem existsUnique_of_start (hR₁ : R₁.KeepsSelections) (hR₂ : R₂.KeepsSelections)
    (m : ∀ {S : O} {τ : t ⟶ S} {i s} (h : InfinityCat.positionMap π τ i = some s)
        (_ : Z (operationAt τ s)),
      (R₁.read _).obj ⟨RootTuple.single (toInputAt h), y₁, h₁⟩ ⟶
        (R₂.read _).obj ⟨RootTuple.single (toInputAt h), y₂, h₂⟩)
    (hm : ∀ {S : O} {τ : t ⟶ S} {i s} (h : InfinityCat.positionMap π τ i = some s)
        (hs : Z (operationAt τ s)),
      (imagedIndex hlift hfac _).IsHomLift
        (𝟙 ((RootTuple.part _).obj (RootTuple.single (toInputAt h)))) (m h hs))
    (ha : ∀ {S S' : O} {τ : t ⟶ S} {β : S ⟶ S'} {i s s'}
      (h : InfinityCat.positionMap π τ i = some s) (h' : InfinityCat.positionMap π β s = some s')
      (h'' : InfinityCat.positionMap π (τ ≫ β) i = some s')
      (hs : Z (operationAt τ s)) (hs' : Z (operationAt (τ ≫ β) s')),
      m h'' hs' ≍ (pullImaged (toFirst rfl h')).map (m h hs)) :
    ∃! d : Comparison R₁ R₂ Z y₁ y₂, ∀ {S : O} {τ : t ⟶ S} {i s}
      (h : InfinityCat.positionMap π τ i = some s) (hs : Z (operationAt τ s)),
        d.app hs (RootTuple.single (toInputAt h)) h₁ h₂ = m h hs := by
  have hZ' {ρ : Operation π} (hρ : Z ρ) {i} (u : ρ ⟶ Operation.identity t i) :
      Z (operationAt u.post ρ.root) := hZ ρ.hom u.post hρ
  have r₁ {ρ : Operation π} {i} (u : ρ ⟶ Operation.identity t i) :=
    R₁.read_comp_single h₁ (toStart_toInputAt u)
  have r₂ {ρ : Operation π} {i} (u : ρ ⟶ Operation.identity t i) :=
    R₂.read_comp_single h₂ (toStart_toInputAt u)
  have key {ρ : Operation π} (hρ : Z ρ) {i} (u : ρ ⟶ Operation.identity t i) :
      ∃ b : (R₁.read ρ).obj ⟨RootTuple.single u, y₁, h₁⟩ ⟶
          (R₂.read ρ).obj ⟨RootTuple.single u, y₂, h₂⟩,
        b ≍ (pullImaged (toStart u)).map (m u.map_root (hZ' hρ u)) ∧
          (imagedIndex hlift hfac ρ).IsHomLift
            (𝟙 ((RootTuple.part ρ).obj (RootTuple.single u))) b :=
    exists_heq_pullImaged (toStart u) (r₁ u) (r₂ u) (hm _ _)
  choose n hn hn' using @key
  have hc {ρ σ : Operation π} (hρ : Z ρ) (hσ : Z σ) (v : ρ ⟶ σ) {i}
      (u : σ ⟶ Operation.identity t i) : n hρ (v ≫ u) ≍ (pullImaged v).map (n hσ u) := by
    have w := toFirst_toInputAt (rfl : u.post ≫ v.post = _) u.map_root v.map_root (v ≫ u).map_root
    have e : toStart (v ≫ u) ≫ toFirst rfl v.map_root = v ≫ toStart u :=
      Operation.Hom.ext (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    refine (hn hρ (v ≫ u)).trans ((map_heq _ (R₁.read_comp_single h₁ w)
      (R₂.read_comp_single h₂ w) (ha u.map_root v.map_root (v ≫ u).map_root (hZ' hσ u)
        (hZ' hρ (v ≫ u)))).trans (HEq.trans ?_ (map_heq (pullImaged v) (r₁ u) (r₂ u)
          (hn hσ u)).symm))
    refine (Functor.hcongr_hom (pullImaged_comp (toStart (v ≫ u)) (toFirst rfl v.map_root))
      (m u.map_root (hZ' hσ u))).symm.trans (HEq.trans ?_ (Functor.hcongr_hom
        (pullImaged_comp v (toStart u)) (m u.map_root (hZ' hσ u))))
    rw [e]
  obtain ⟨d, hd, hu⟩ := existsUnique_of_single (Z := Z) (fun {ρ} hρ {i} u => n hρ u)
    (fun {ρ} hρ {i} u => hn' hρ u) (fun {ρ σ} hρ hσ v {i} u => hc hρ hσ v u) hR₁ hR₂
  refine ⟨d, fun {S τ i s} h hs => ?_, fun d' hd' => hu d' fun {ρ} hρ {i} u => ?_⟩
  · have e : toStart (toInputAt h) = 𝟙 (operationAt τ s) := Operation.Hom.ext rfl rfl
    have hm' : (imagedIndex hlift hfac (operationAt τ s)).IsHomLift (𝟙 (FinPtd.of 1)) (m h hs) :=
      (ULift.ext _ _ (PartTuple.card_ofSet_singleton (F := π) i) : (RootTuple.part _).obj
        (RootTuple.single (toInputAt h)) = FinPtd.of 1) ▸ hm h hs
    refine (hd hs (toInputAt h)).trans (eq_of_heq ((hn hs (toInputAt h)).trans ?_))
    refine (congr_arg_heq (fun v => (pullImaged v).map (m h hs)) e).trans ?_
    exact pullImaged_id_map (R₁.read_comp_single h₁ (Category.id_comp _)).symm
      (R₂.read_comp_single h₂ (Category.id_comp _)).symm hm'
  · refine eq_of_heq (HEq.trans ?_ ((d'.along hρ (hZ' hρ u) (toStart u)
      (RootTuple.single (toInputAt u.map_root)) h₁ h₂).trans
        ((heq_of_eq (congrArg (pullImaged (toStart u)).map (hd' _ _))).trans (hn hρ u).symm)))
    exact congr_arg_heq (fun v : ρ ⟶ Operation.identity t i =>
      d'.app hρ (RootTuple.single v) h₁ h₂) (toStart_toInputAt u).symm

end Comparison

end SatakeTheory.MainEquivalence

end
