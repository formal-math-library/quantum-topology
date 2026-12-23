/-
The tower of a split manifold.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Level
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Sections
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Step
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# The tower of a split manifold

The steps of the tower are put together.  Over a frame in which the extensions by functions with
values in rational spaces split and their cocycles take prescribed values on the circles, the two
sides go compatibly into all levels of the tower over the lines of the product of the strands,
killing the slope and sending each circle to the variable of its line.  So a side goes
injectively, as soon as the kernel of its map to the frame's group is free and different circles
of it lie on different lines.  Likewise sections down a chain of fillings show that a map
between groups over `P` is injective when its source has such a kernel.

## Main definitions

* `Manifold3.CyclicSurgery.Tower.Frame.Lines`: the lines of the product of the strands.

## Main results

* `Manifold3.CyclicSurgery.Tower.Frame.exists_tower`
* `Manifold3.CyclicSurgery.Tower.Frame.exists_injective`
* `Manifold3.CyclicSurgery.Tower.injective_of_levels`, `HasSections.injective_comp`

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.CyclicSurgery.Tower

universe u

/-- Generators of a free group are independent in a rational space as soon as some family that
generates the abelianisation is. -/
theorem linearIndependent_of_generators {X S V : Type*} [AddCommGroup V] [Module ℚ V]
    (ℓ : FreeGroup X →* Multiplicative V) (s : S → FreeGroup X)
    (hgen : Subgroup.closure (Set.range s) ⊔ commutator (FreeGroup X) = ⊤)
    (hs : LinearIndependent ℚ fun i => (ℓ (s i)).toAdd) :
    LinearIndependent ℚ fun x => (ℓ (FreeGroup.of x)).toAdd := by
  set ab : FreeGroup X →* Multiplicative (X →₀ ℚ) :=
    FreeGroup.lift fun x => .ofAdd (Finsupp.single x 1)
  set L := Finsupp.linearCombination ℚ fun x => (ℓ (FreeGroup.of x)).toAdd
  have hL : L.toAddMonoidHom.toMultiplicative.comp ab = ℓ := FreeGroup.ext_hom _ _ fun x => by
    simp [ab, L]
  set U := Submodule.span ℚ (Set.range fun i => (ab (s i)).toAdd)
  have hU : U = ⊤ := by
    have h : (⊤ : Subgroup (FreeGroup X)) ≤ U.toAddSubgroup.toSubgroup.comap ab := by
      rw [← hgen, sup_le_iff, Subgroup.closure_le]
      refine ⟨?_, fun g hg => ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, rfl⟩
      · rw [Subgroup.mem_comap, Abelianization.commutator_subset_ker ab hg]
        exact one_mem _
    rw [eq_top_iff, ← (Finsupp.basisSingleOne (R := ℚ) (ι := X)).span_eq,
      Finsupp.coe_basisSingleOne, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    simpa [ab] using h (Subgroup.mem_top (FreeGroup.of x))
  refine linearIndependent_iff.2 fun c hc => ?_
  obtain ⟨b, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1
    (show c ∈ U from hU ▸ Submodule.mem_top)
  have hb : Finsupp.linearCombination ℚ (fun i => (ℓ (s i)).toAdd) b = 0 := by
    rw [show (fun i => (ℓ (s i)).toAdd) = L ∘ fun i => (ab (s i)).toAdd from funext fun i =>
      congrArg Multiplicative.toAdd (DFunLike.congr_fun hL (s i)).symm,
      ← Finsupp.apply_linearCombination]
    exact (congrArg L (Finsupp.linearCombination_apply ℚ b)).trans hc
  rw [linearIndependent_iff.1 hs b hb, Finsupp.sum_zero_index]

/-- The values on conjugates of an element over `1` with central value are shifted. -/
theorem map_conj_eq_fibre {I P N V : Type*} [Group I] [Group P] [Group N] [AddCommGroup V]
    {κ : Multiplicative V →* N} (hκ : ∀ v n, Commute (κ v) n) {p : I →* P}
    (φ : I →* N ≀ᵣ P) (hφ : ∀ g, (φ g).right = p g) (g : I) {y : I} {f : P → V}
    (hy : φ y = fibre κ f) : φ (g * y * g⁻¹) = fibre κ fun x => f ((p g)⁻¹ * x) := by
  rw [map_mul, map_mul, hy, mul_fibre hκ, hφ, mul_assoc, ← map_mul, mul_inv_cancel, map_one,
    mul_one]

/-- Dependent recursion. -/
theorem exists_seq {α : ℕ → Type*} (x₀ : α 0) {R : ∀ n, α n → α (n + 1) → Prop}
    (h : ∀ n x, ∃ y, R n x y) : ∃ x : ∀ n, α n, x 0 = x₀ ∧ ∀ n, R n (x n) (x (n + 1)) :=
  ⟨fun n => Nat.rec x₀ (fun n x => (h n x).choose) n, rfl, fun n => (h n _).choose_spec⟩

/-- Maps of the bases compose. -/
theorem mapBase_comp_comp {I P N N' N'' : Type*} [Group I] [Group P] [Group N] [Group N']
    [Group N''] {f : N' →* N''} {g : N →* N'} {h : N →* N''} (hfg : ∀ x, f (g x) = h x)
    (φ : I →* N ≀ᵣ P) :
    (mapBase f).comp ((mapBase g).comp φ) = (mapBase h).comp φ := by
  ext a x <;> simp [hfg]

/-- The maps of the levels compose. -/
theorem mapBase_levelMap_comp {Λ : Type*} {I P : Type*} [Group I] [Group P] {l m n : ℕ}
    (h₁ : l ≤ m) (h₂ : m ≤ n) (φ : I →* Level Λ n ≀ᵣ P) :
    (mapBase (levelMap h₁)).comp ((mapBase (levelMap h₂)).comp φ) =
      (mapBase (levelMap (h₁.trans h₂))).comp φ :=
  mapBase_comp_comp (levelMap_trans h₁ h₂) φ

/-- **Detection in the levels.** A group over `P` with free kernel goes injectively into the
levels when the conjugates of the marked elements lead to different variables. -/
theorem injective_of_levels {I : Type*} {P : Type*} {Λ J : Type*} [Group I] [Group P] (p : I →* P)
    [IsFreeGroup p.ker] (e : J → I) (hker : p.ker ≤ Subgroup.normalClosure (Set.range e))
    (he : ∀ j, p (e j) = 1) (ψ : ∀ n, I →* Level Λ (n + 1) ≀ᵣ P)
    (hright : ∀ n g, (ψ n g).right = p g)
    (hcompat : ∀ n, (mapBase (levelMap (Nat.succ_pos n))).comp (ψ n) = ψ 0) (var : P → J → Λ)
    (hval : ∀ g j,
      (ψ 0 (g * e j * g⁻¹)).left 1 = levelKappa 0 (.ofAdd (variableOne Λ (var (p g) j))))
    (hsep : ∀ g g' j j', var (p g) j = var (p g') j' → p g = p g' ∧ j = j') {g : I}
    (hg : ∀ n, ψ n g = 1) : g = 1 := by
  have hgK : g ∈ p.ker := by rw [MonoidHom.mem_ker, ← hright 0 g, hg 0]; rfl
  let χ : ∀ n, p.ker →* Level Λ (n + 1) := fun n =>
    MonoidHom.mk' (fun y => (ψ n y).left 1) fun a b => by
      simp [hright, MonoidHom.mem_ker.1 a.2]
  have hmem : ∀ c j, c * e j * c⁻¹ ∈ p.ker := fun c j => by simp [he]
  have hle : ∀ H : Subgroup p.ker, (∀ c j, (⟨_, hmem c j⟩ : p.ker) ∈ H) → H = ⊤ := fun H hH => by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨y', hy', hy''⟩ := (show Subgroup.normalClosure (Set.range e) ≤ H.map p.ker.subtype from
      (Subgroup.closure_le _).2 fun z hz => by
        obtain ⟨_, ⟨j, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hz
        obtain ⟨c, rfl⟩ := isConj_iff.1 hc
        exact ⟨_, hH c j, rfl⟩) (hker y.2)
    rwa [← Subtype.ext (a1 := y') hy'']
  have hχ0 : ∀ y, χ 0 y ∈ (levelKappa 0).range := fun y =>
    (hle ((levelKappa 0).range.comap (χ 0)) fun c j => ⟨_, (hval c j).symm⟩).symm ▸
      Subgroup.mem_top y |> (id : y ∈ (levelKappa 0).range.comap (χ 0) → _)
  let ℓ : p.ker →* Multiplicative (FreeAlgebra.gradedPart ℚ Λ 1) :=
    (MonoidHom.ofInjective (levelKappa_injective 0)).symm.toMonoidHom.comp
      ((χ 0).codRestrict _ hχ0)
  have hℓ : ∀ y, levelKappa 0 (ℓ y) = χ 0 y := fun y => by
    simp [ℓ, ← MonoidHom.ofInjective_apply (levelKappa_injective 0)]
  set R := {l | ∃ c j, l = var (p c) j}
  choose c j hl using fun l : R => l.2
  let s : R → p.ker := fun l => ⟨_, hmem (c l) (j l)⟩
  have hs : ∀ l, (ℓ (s l)).toAdd = variableOne Λ l.1 := fun l => by
    refine Multiplicative.ofAdd.injective (levelKappa_injective 0 ((hℓ _).trans ?_))
    exact (hval (c l) (j l)).trans (by rw [← hl l])
  set H := Subgroup.closure (Set.range s) ⊔ commutator p.ker
  have hH : H = ⊤ := hle H fun d i => by
    set l : R := ⟨_, d, i, rfl⟩
    obtain ⟨hd, hji⟩ := hsep d (c l) i (j l) (hl l)
    have ha : d * (c l)⁻¹ ∈ p.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hd, mul_inv_cancel]
    set u : p.ker := ⟨_, ha⟩
    have he' : (⟨_, hmem d i⟩ : p.ker) = u * s l * u⁻¹ * (s l)⁻¹ * s l :=
      Subtype.ext (by simp [u, s, ← hji]; group)
    rw [he']
    exact mul_mem ((le_sup_right : _ ≤ H) (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top u) (Subgroup.mem_top (s l))))
      ((le_sup_left : _ ≤ H) (Subgroup.subset_closure ⟨l, rfl⟩))
  let e' := IsFreeGroup.toFreeGroup p.ker
  have hind := linearIndependent_of_generators (ℓ.comp e'.symm.toMonoidHom) (e' ∘ s) (by
      have h := congrArg (Subgroup.map e'.toMonoidHom) hH
      rw [Subgroup.map_sup, MonoidHom.map_closure, commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ e'.surjective, ← commutator_def, ← Set.range_comp] at h
      exact h)
    (by
      have h : (fun l => ((ℓ.comp e'.symm.toMonoidHom) ((e' ∘ s) l)).toAdd) =
          variableOne Λ ∘ Subtype.val := funext fun l => by simp [hs]
      rw [h]
      exact linearIndependent_variableOne.comp _ Subtype.val_injective)
  by_contra hne
  obtain ⟨n, hn, hdet⟩ := exists_forall_ne_one (k := e' ⟨g, hgK⟩)
    (fun h => hne (congrArg Subtype.val (e'.map_eq_one_iff.1 h))) hind
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine hdet ((χ m).comp e'.symm.toMonoidHom) (fun x => ?_) ?_
  · refine Eq.trans ?_ (hℓ _).symm
    exact congrFun (congrArg RegularWreathProduct.left
      (DFunLike.congr_fun (hcompat m) _)) 1
  · show (ψ m _).left 1 = 1
    rw [MulEquiv.coe_toMonoidHom, e'.symm_apply_apply]
    simp [hg m]

/-- A group with sections lifts from each level to the next. -/
theorem HasSections.exists_lift_level {Λ : Type u} {G P : Type u} [Group G] [Group P] {J : Type*}
    {p : G →* P} {e : J → G} (h : HasSections p e) {n : ℕ} (φ : G →* Level Λ n ≀ᵣ P)
    (hφ : ∀ g, (φ g).right = p g) :
    ∃ ψ : G →* Level Λ (n + 1) ≀ᵣ P, (mapBase (levelMap n.le_succ)).comp ψ = φ :=
  let ⟨ψ, hψ, _⟩ := (h.restrict (Empty.elim : Empty → J) fun x => x.elim).exists_lift
    (levelKappa_commute n) (levelKappa_injective n) (levelMap_surjective _)
    (levelMap_eq_one_iff n) φ hφ Empty.elim fun x => x.elim
  ⟨ψ, hψ⟩

/-- **Injectivity from sections.** A map over `P` is injective if its source has a free kernel,
generated normally by elements whose images are marked elements of a group with sections. -/
theorem HasSections.injective_comp {G P : Type u} [Group G] [Group P] {J : Type u} {I : Type*}
    [Group I] {p : G →* P} {h : I →* G} (e : J → I) (hsec : HasSections p (h ∘ e))
    [IsFreeGroup (p.comp h).ker] (hker : (p.comp h).ker ≤ Subgroup.normalClosure (Set.range e))
    (he : ∀ j, p (h (e j)) = 1) : Function.Injective h := by
  obtain ⟨d, hd, hde⟩ := hsec.exists_cocycle he (fun j x => variableOne (P × J) (x, j))
  let φ := twist (levelKappa_commute 0) (RegularWreathProduct.inl.comp p) (fun _ => rfl) hd
  let T (n : ℕ) : Type u := {ψ : G →* Level (P × J) (n + 1) ≀ᵣ P // ∀ g, (ψ g).right = p g}
  obtain ⟨ψ, hzero, hsucc⟩ := exists_seq (α := T) ⟨φ, twist_right _ _ _ _⟩
    (R := fun n x y => (mapBase (levelMap (n + 1).le_succ)).comp y.1 = x.1) fun n x => by
      obtain ⟨χ, hχ⟩ := hsec.exists_lift_level x.1 x.2
      exact ⟨⟨χ, fun g => by rw [← x.2 g, ← hχ, MonoidHom.comp_apply, mapBase_right]⟩, hχ⟩
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  refine injective_of_levels (p.comp h) e hker he (fun n => (ψ n).1.comp h)
    (fun n g => (ψ n).2 _) (fun n => ?_) (fun x j => (x⁻¹, j)) (fun c j => ?_)
    (fun c c' j j' hcj => ⟨inv_injective (congrArg Prod.fst hcj), congrArg Prod.snd hcj⟩)
    fun n => by simp [hg]
  · induction n with
    | zero => ext g : 1; ext x <;> simp [levelMap_self]
    | succ n ih =>
      exact (mapBase_levelMap_comp (Nat.succ_pos n) (n + 1).le_succ _).symm.trans
        ((congrArg (fun f => (mapBase _).comp (f.comp h)) (hsucc n)).trans ih)
  · show ((ψ 0).1 (h _)).left 1 = _
    rw [hzero, map_mul h, map_mul h, map_inv h, map_conj_eq_fibre (levelKappa_commute 0) φ
      (twist_right _ _ _ _) (h c) (f := fun x => variableOne (P × J) (x, j))]
    · simp
    · show φ ((h ∘ e) j) = _
      refine (twist_apply (levelKappa_commute 0) (RegularWreathProduct.inl.comp p) (fun _ => rfl)
        hd _).trans ?_
      rw [hde j]
      simp only [MonoidHom.comp_apply, Function.comp_apply, he, map_one, mul_one]

namespace Frame

variable {D : Type*} {Ip Im P : Type u} [Group D] [Group Ip] [Group Im] [Group P]
  (F : Frame D Ip Im P)

/-- The lines of the product of the strands. -/
abbrev Lines : Type u := Quotient (QuotientGroup.rightRel (Subgroup.zpowers F.word))

/-- The line of a point. -/
def line (x : P) : F.Lines := Quotient.mk _ x

theorem line_word_mul (x : P) : F.line (F.word⁻¹ * x) = F.line x :=
  Quotient.sound (QuotientGroup.rightRel_apply.2 (by simp))

theorem line_eq_iff {x y : P} : F.line x = F.line y ↔ ∃ i : ℤ, F.word ^ i = y * x⁻¹ := by
  rw [line, line, Quotient.eq, QuotientGroup.rightRel_apply, Subgroup.mem_zpowers_iff]

variable
  (hSp : ∀ n (φ : Ip →* Level F.Lines n ≀ᵣ P), (∀ g, (φ g).right = F.pp g) →
    ∃ ψ : Ip →* Level F.Lines (n + 1) ≀ᵣ P, (mapBase (levelMap n.le_succ)).comp ψ = φ)
  (hSm : ∀ n (φ : Im →* Level F.Lines n ≀ᵣ P), (∀ g, (φ g).right = F.pm g) →
    ∃ ψ : Im →* Level F.Lines (n + 1) ≀ᵣ P, (mapBase (levelMap n.le_succ)).comp ψ = φ)
  (hLp : ∀ (V : Type u) [AddCommGroup V] [Module ℚ V] (f : ℕ → P → V), ∃ d : Ip → P → V,
    IsCocycle F.pp d ∧ ∀ j < F.num, d (F.ip (F.e (2 * j))) = f j)
  (hLm : ∀ (V : Type u) [AddCommGroup V] [Module ℚ V] (f : ℕ → P → V), ∃ d : Im → P → V,
    IsCocycle F.pm d ∧ ∀ j < F.num, d (F.im (F.e (2 * j + 1))) = f j)
  (hgauge : ∀ (V : Type u) [AddCommGroup V] [Module ℚ V] (σ : P → V),
    (∀ x, σ (F.word⁻¹ * x) = σ x) → ∃ δ : Ip → P → V, IsCocycle F.pp δ ∧
      (∀ d x, δ (F.ip d) x = 0) ∧ ∀ x, F.orbitSum
        (strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j)) (fun j => δ (F.a j))
          (fun _ _ => 0) F.num) x = σ x)
  (k : ℤ)

/-- A pair of homomorphisms into the level `n` that glues to the filling. -/
abbrev Glues (n : ℕ) (ψp : Ip →* Level F.Lines n ≀ᵣ P) (ψm : Im →* Level F.Lines n ≀ᵣ P) : Prop :=
  (∀ g, (ψp g).right = F.pp g) ∧ (∀ g, (ψm g).right = F.pm g) ∧
    (∀ d, ψp (F.ip d) = ψm (F.im d)) ∧ F.relator ψp ψm k = 1

include hLp hLm hgauge in
/-- The first level. -/
theorem exists_glues_one :
    ∃ ψp ψm, F.Glues k 1 ψp ψm ∧ ∀ j < F.num, ψp (F.ip (F.e (2 * j))) =
      fibre (levelKappa 0) fun x => variableOne F.Lines (F.line ((F.prod j)⁻¹ * x)) := by
  have hrel : F.relator F.pp F.pm k = 1 := by
    rw [relator, F.map_e 0 (Nat.zero_le _), one_zpow, mul_one]
    exact F.word_pow
  obtain ⟨ψp, ψm, hp, hm, -, -, hag, hrel', hval⟩ := F.exists_step (levelKappa_commute 0)
    (levelMap_eq_one_iff 0) (levelKappa_injective 0) (hLp _) (hLm _) (hgauge _)
    (φp := RegularWreathProduct.inl.comp F.pp) (φm := RegularWreathProduct.inl.comp F.pm)
    (fun _ => rfl) (fun _ => rfl) (fun d => by simp [F.comm]) (k := k)
    (by rw [F.relator_comp, hrel, map_one, map_one])
    (v := fun x => variableOne F.Lines (F.line x)) fun x => by simp only [F.line_word_mul]
  refine ⟨ψp, ψm, ⟨hp, hm, hag, hrel'⟩, fun j => ?_⟩
  induction j with
  | zero =>
    intro _
    rw [Nat.mul_zero, hval fun l hl => by simp [F.comm]]
    simp [F.map_e 0 (Nat.zero_le _), prod, strandWord]
  | succ j ih =>
    intro hj
    have h1 := map_conj_eq_fibre (levelKappa_commute 0) ψp hp (F.a j) (ih (by omega))
    rw [F.conj_plus j (by omega), hag] at h1
    have h2 := map_conj_eq_fibre (levelKappa_commute 0) ψm hm (F.b j) h1
    rw [F.conj_minus j (by omega), ← hag] at h2
    rw [show 2 * (j + 1) = 2 * j + 2 from rfl, h2]
    simp [prod_succ, mul_assoc]

include hSp hSm hLp hLm hgauge in
/-- The next level. -/
theorem exists_glues_succ {n : ℕ} {φp : Ip →* Level F.Lines n ≀ᵣ P}
    {φm : Im →* Level F.Lines n ≀ᵣ P} (h : F.Glues k n φp φm) :
    ∃ ψp ψm, F.Glues k (n + 1) ψp ψm ∧ (mapBase (levelMap n.le_succ)).comp ψp = φp ∧
      (mapBase (levelMap n.le_succ)).comp ψm = φm := by
  obtain ⟨hp, hm, hag, hrel⟩ := h
  obtain ⟨χp, hχp⟩ := hSp n φp hp
  obtain ⟨χm, hχm⟩ := hSm n φm hm
  have hrp : ∀ g, (χp g).right = F.pp g := fun g => by
    rw [← hp g, ← hχp, MonoidHom.comp_apply, mapBase_right]
  have hrm : ∀ g, (χm g).right = F.pm g := fun g => by
    rw [← hm g, ← hχm, MonoidHom.comp_apply, mapBase_right]
  have hmod : ∀ d, mapBase (levelMap n.le_succ) (χp (F.ip d)) =
      mapBase (levelMap n.le_succ) (χm (F.im d)) := fun d => by
    rw [← MonoidHom.comp_apply, hχp, ← MonoidHom.comp_apply _ χm, hχm, hag]
  have hrel' : mapBase (levelMap n.le_succ) (F.relator χp χm k) = 1 := by
    rw [← F.relator_comp, hχp, hχm, hrel]
  obtain ⟨ψp, ψm, h1, h2, h3, h4, h5, h6, -⟩ := F.exists_step (levelKappa_commute n)
    (levelMap_eq_one_iff n) (levelKappa_injective n) (hLp _) (hLm _) (hgauge _)
    (φp := χp) (φm := χm) hrp hrm hmod (k := k) hrel' (v := fun _ => 0) fun _ => rfl
  exact ⟨ψp, ψm, ⟨h1, h2, h5, h6⟩, h3.trans hχp, h4.trans hχm⟩

include hSp hSm hLp hLm hgauge in
/-- **The tower.** -/
theorem exists_tower :
    ∃ (ψp : ∀ n, Ip →* Level F.Lines (n + 1) ≀ᵣ P) (ψm : ∀ n, Im →* Level F.Lines (n + 1) ≀ᵣ P),
      (∀ n, F.Glues k (n + 1) (ψp n) (ψm n)) ∧
      (∀ n, (mapBase (levelMap (Nat.succ_pos n))).comp (ψp n) = ψp 0 ∧
        (mapBase (levelMap (Nat.succ_pos n))).comp (ψm n) = ψm 0) ∧
      (∀ g, ∀ j < F.num, (ψp 0 (g * F.ip (F.e (2 * j)) * g⁻¹)).left 1 =
        levelKappa 0 (.ofAdd (variableOne F.Lines (F.line ((F.prod j)⁻¹ * (F.pp g)⁻¹))))) ∧
      ∀ g, ∀ j < F.num, (ψm 0 (g * F.im (F.e (2 * j + 1)) * g⁻¹)).left 1 =
        levelKappa 0 (.ofAdd (variableOne F.Lines
          (F.line ((F.prod j)⁻¹ * ((F.pp (F.a j))⁻¹ * (F.pm g)⁻¹))))) := by
  obtain ⟨ψp, ψm, h₁, hval⟩ := F.exists_glues_one hLp hLm hgauge k
  let T (n : ℕ) : Type _ := {ψ : (Ip →* Level F.Lines (n + 1) ≀ᵣ P) ×
    (Im →* Level F.Lines (n + 1) ≀ᵣ P) // F.Glues k (n + 1) ψ.1 ψ.2}
  obtain ⟨seq, hzero, hsucc⟩ := exists_seq (α := T) ⟨(ψp, ψm), h₁⟩
    (R := fun n x y => (mapBase (levelMap (n + 1).le_succ)).comp y.1.1 = x.1.1 ∧
      (mapBase (levelMap (n + 1).le_succ)).comp y.1.2 = x.1.2) fun n x => by
      obtain ⟨χp, χm, hχ, hcomp⟩ := F.exists_glues_succ hSp hSm hLp hLm hgauge k x.2
      exact ⟨⟨(χp, χm), hχ⟩, hcomp⟩
  refine ⟨fun n => (seq n).1.1, fun n => (seq n).1.2, fun n => (seq n).2, fun n => ?_,
    fun g j hj => ?_, fun g j hj => ?_⟩
  · induction n with
    | zero => constructor <;> ext g : 1 <;> ext x <;> simp [levelMap_self]
    | succ n ih =>
      exact ⟨(mapBase_levelMap_comp (Nat.succ_pos n) (n + 1).le_succ (seq (n + 1)).1.1).symm.trans
          ((congrArg _ (hsucc n).1).trans ih.1),
        (mapBase_levelMap_comp (Nat.succ_pos n) (n + 1).le_succ (seq (n + 1)).1.2).symm.trans
          ((congrArg _ (hsucc n).2).trans ih.2)⟩
  · show ((seq 0).1.1 _).left 1 = _
    rw [hzero]
    rw [map_conj_eq_fibre (levelKappa_commute 0) ψp h₁.1 g (hval j hj)]
    simp
  · show ((seq 0).1.2 _).left 1 = _
    rw [hzero]
    have h := map_conj_eq_fibre (levelKappa_commute 0) ψp h₁.1 (F.a j) (hval j hj)
    rw [F.conj_plus j hj, h₁.2.2.1] at h
    show (ψm _).left 1 = _
    rw [map_conj_eq_fibre (levelKappa_commute 0) ψm h₁.2.1 g h]
    simp

omit hSp hSm hLp hLm in
include hgauge in
/-- **The sides inject.** The homomorphisms into the tower are injective on each side whose kernel
over `P` is free and whose circles lie on different lines. -/
theorem exists_injective
    (hp : HasSections F.pp fun j : Fin F.num => F.ip (F.e (2 * j)))
    (hm : HasSections F.pm fun j : Fin F.num => F.im (F.e (2 * j + 1))) :
    ∃ (W : Type u) (_ : Group W) (ψp : Ip →* W) (ψm : Im →* W),
      (∀ d, ψp (F.ip d) = ψm (F.im d)) ∧ F.relator ψp ψm k = 1 ∧
      (IsFreeGroup F.pp.ker →
        F.pp.ker ≤ Subgroup.normalClosure (Set.range fun j : Fin F.num => F.ip (F.e (2 * j))) →
        (∀ j < F.num, ∀ j' < F.num, ∀ i : ℤ, ∀ h : Ip,
          F.prod j * F.word ^ i * (F.prod j')⁻¹ = F.pp h → j = j' ∧ F.pp h = 1) →
        Function.Injective ψp) ∧
      (IsFreeGroup F.pm.ker →
        F.pm.ker ≤ Subgroup.normalClosure
          (Set.range fun j : Fin F.num => F.im (F.e (2 * j + 1))) →
        (∀ j < F.num, ∀ j' < F.num, ∀ i : ℤ, ∀ h : Im,
          F.pp (F.a j) * F.prod j * F.word ^ i * (F.pp (F.a j') * F.prod j')⁻¹ = F.pm h →
            j = j' ∧ F.pm h = 1) →
        Function.Injective ψm) := by
  obtain ⟨ψp, ψm, hglue, hcompat, hvalp, hvalm⟩ := F.exists_tower
    (fun _ φ hφ => hp.exists_lift_level φ hφ) (fun _ φ hφ => hm.exists_lift_level φ hφ)
    (fun V _ _ f => by
      obtain ⟨d, hd, hde⟩ := hp.exists_cocycle
        (fun j => F.map_e _ (by have := j.2; omega)) fun j => f j
      exact ⟨d, hd, fun j hj => hde ⟨j, hj⟩⟩)
    (fun V _ _ f => by
      obtain ⟨d, hd, hde⟩ := hm.exists_cocycle
        (fun j => F.map_e_minus (by have := j.2; omega)) fun j => f j
      exact ⟨d, hd, fun j hj => hde ⟨j, hj⟩⟩)
    hgauge k
  refine ⟨∀ n, Level F.Lines (n + 1) ≀ᵣ P, inferInstance, MonoidHom.pi ψp, MonoidHom.pi ψm,
    fun d => funext fun n => (hglue n).2.2.1 d, funext fun n => ?_, fun hfree hker hsep => ?_,
    fun hfree hker hsep => ?_⟩
  · exact (F.relator_comp (Pi.evalMonoidHom (fun n => Level F.Lines (n + 1) ≀ᵣ P) n)
      (MonoidHom.pi ψp) (MonoidHom.pi ψm) k).symm.trans (hglue n).2.2.2
  · refine (injective_iff_map_eq_one _).2 fun g hg => ?_
    refine injective_of_levels F.pp _ hker (fun j => F.map_e _ (by have := j.2; omega)) ψp
      (fun n => (hglue n).1) (fun n => (hcompat n).1)
      (fun x j => F.line ((F.prod j.1)⁻¹ * x⁻¹))
      (fun c j => hvalp c j.1 j.2) (fun c c' j j' hcj => ?_) fun n => congrFun hg n
    obtain ⟨i, hi⟩ := F.line_eq_iff.1 hcj
    obtain ⟨hj, hc⟩ := hsep j'.1 j'.2 j.1 j.2 i (c'⁻¹ * c) (by rw [hi]; simp [mul_assoc])
    rw [map_mul, map_inv, inv_mul_eq_one] at hc
    exact ⟨hc.symm, Fin.ext hj.symm⟩
  · refine (injective_iff_map_eq_one _).2 fun g hg => ?_
    refine injective_of_levels F.pm _ hker (fun j => F.map_e_minus (by have := j.2; omega)) ψm
      (fun n => (hglue n).2.1) (fun n => (hcompat n).2)
      (fun x j => F.line ((F.prod j.1)⁻¹ * ((F.pp (F.a j.1))⁻¹ * x⁻¹)))
      (fun c j => hvalm c j.1 j.2) (fun c c' j j' hcj => ?_) fun n => congrFun hg n
    obtain ⟨i, hi⟩ := F.line_eq_iff.1 hcj
    obtain ⟨hj, hc⟩ := hsep j'.1 j'.2 j.1 j.2 i (c'⁻¹ * c) (by rw [hi]; simp [mul_assoc])
    rw [map_mul, map_inv, inv_mul_eq_one] at hc
    exact ⟨hc.symm, Fin.ext hj.symm⟩

end Frame

end Manifold3.CyclicSurgery.Tower
