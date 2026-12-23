import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.FlagTheory
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.GeneralLines
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.Splitting

/-!
# The `ℓ`-adic cohomology of the quotient stacks of webs

The `ℓ`-adic cohomology groups of a quotient stack in the degrees of one parity, each with the twist
that belongs to its degree, form a module with inverse images for smooth maps and with the products
with the Chern classes of characters.

## Main definitions

* `WebsterWilliamson.QuotientStack.Piece`: the cohomology in one degree.
* `WebsterWilliamson.QuotientStack.ChernClasses.mulSum`: the product with a Chern class.
* `WebsterWilliamson.QuotientStack.pullSum`: the inverse image.
* `WebsterWilliamson.QuotientStack.ChernClasses.flagTheory`: the cohomology in the degrees of one
  parity, for all quotient stacks.

## Main results

* `WebsterWilliamson.QuotientStack.bijective_sum_mulSum_pow`: the powers of a Chern class are a
  basis, if they are a basis in each degree.
-/

open CategoryTheory Limits Abelian StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open scoped DirectSum

noncomputable section

universe w w' v v' u u'

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {B : Type u'} [Category.{v'} B]
  [Abelian B] [HasExt.{w'} B] {U : A ⥤ B} [U.Additive] [PreservesFiniteLimits U]
  [PreservesFiniteColimits U] {ι : Type*} [Fintype ι] {M : ι → A} {N : B} {d : ι → ℕ}
  {x : ∀ i, Ext (U.obj (M i)) N (d i)} {X : A} {n : ℕ}

/-- A basis of the extensions, with other groups as coefficients and as target. -/
theorem IsExtBasis.bijective_sum (h : IsExtBasis U x X n) {Q : Type*} [Fintype Q] {E : Q → Type*}
    {E' : Type*} [AddCommGroup E'] (σ : {i // d i ≤ n} ≃ Q)
    (e : ∀ i, Ext X (M i.1) (n - d i.1) ≃ E (σ i)) (ψ : Ext (U.obj X) N n ≃+ E')
    {f : ∀ q, E q → E'} (hf : ∀ i v, f (σ i) (e i v) =
      ψ ((v.mapExactFunctor U).comp (x i.1) (Nat.sub_add_cancel i.2))) :
    Function.Bijective fun y : ∀ q, E q ↦ ∑ q, f q (y q) := by
  let e' := σ.piCongr e
  refine (Function.Bijective.of_comp_iff _ e'.bijective).1 ?_
  refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mpr
    (ψ.bijective.comp ((isExtBasis_iff U x).1 h))
  refine (σ.sum_comp fun q ↦ f q (e' g q)).symm.trans
    (.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (map_sum ψ _ _).symm)
  rw [σ.piCongr_apply_apply e g i, hf]

end StatementNotions.EtaleCohomology

/-- A map of direct sums is bijective, if its components depend on finitely many components each,
in different degrees for different indices, and bijectively. -/
theorem DirectSum.bijective_of_pieces {ι : Type*} {δ : ι → ℕ} {E E' : ℕ → Type*}
    [∀ n, AddCommGroup (E n)] [∀ n, AddCommGroup (E' n)] {Φ : (ι → ⨁ n, E n) → ⨁ n, E' n}
    (φ : ∀ n, (∀ q : {q : ι × ℕ // q.2 + δ q.1 = n}, E q.1.2) →+ E' n)
    (hΦ : ∀ y n, Φ y n = φ n fun q ↦ y q.1.1 q.1.2) (h : ∀ n, Function.Bijective (φ n)) :
    Function.Bijective Φ := by
  classical
  refine ⟨fun y y' hy ↦ funext fun i ↦ DFinsupp.ext fun j ↦ ?_, fun z ↦ ?_⟩
  · have := (h (j + δ i)).1 ((hΦ y _).symm.trans ((congrArg (· (j + δ i)) hy).trans (hΦ y' _)))
    exact congrFun this ⟨(i, j), rfl⟩
  · choose g hg using fun n ↦ (h n).2 (z n)
    have hg' (n) (hn : n ∉ z.support) : g n = 0 :=
      (h n).1 ((hg n).trans ((DFinsupp.notMem_support_iff.1 hn).trans (map_zero _).symm))
    obtain ⟨m, hm⟩ := z.support.exists_nat_subset_range
    let y (i : ι) : ⨁ n, E n := DirectSum.mk E (Finset.range m) fun j ↦ g (j + δ i) ⟨(i, j), rfl⟩
    have hy (i j) : y i j = g (j + δ i) ⟨(i, j), rfl⟩ := by
      by_cases hj : j ∈ Finset.range m
      · exact DirectSum.mk_apply_of_mem hj
      · refine (DirectSum.mk_apply_of_notMem hj).trans ?_
        rw [hg' _ fun h ↦ hj (Finset.mem_range.2 (lt_of_le_of_lt (Nat.le_add_right _ _)
          (Finset.mem_range.1 (hm h))))]
        rfl
    refine ⟨y, DFinsupp.ext fun n ↦ (hΦ y n).trans (.trans (congrArg _ (funext fun q ↦ ?_)) (hg n))⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := q
    exact hy i j

namespace WebsterWilliamson

/-- A map of webs that splits off an index replaces the group of a vector bundle by the matrices
that preserve a line and a complement. -/
theorem Web.Hom.IsSplit.isSplitting {N : ℕ} {W W' : Web N} {f : W'.Hom W} {x : W.Edge} {p : Fin N}
    {k : Type} [CommRing k] (h : f.IsSplit x p) :
    (W.blockBundle k x (W.edge x p)).IsSplitting ⟨p, rfl⟩ (f.map k) h.character :=
  isSplitting_map h.bijective_vertex h.vertex_eq h.bijective_edge (fun _ hy i j ↦ h.edge_eq hy i j)
    _ fun i j hi hj hij ↦ (h.edge_eq_iff i j).2 (.inr ⟨hi, hj, hij⟩)

namespace QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

section Piece

variable (F ℓ) (S T : QuotientStack k) (b : ℤ) (ε n : ℕ)

/-- The cohomology of a quotient stack in the degree `2 n + ε`. -/
def Piece : Type w :=
  Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
    (constantSheaf F ℓ ∅ (b + n)) (2 * n + ε)

instance : AddCommGroup (Piece F ℓ S b ε n) :=
  Ext.instAddCommGroup (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))

instance : Module ℤ_[ℓ] (Piece F ℓ S b ε n) :=
  Ext.instModule (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))

end Piece

variable (c : ChernClasses.{w} k F ℓ) {S T : QuotientStack k} {b : ℤ} {ε : ℕ}

namespace ChernClasses

/-- The product with the Chern class of a character. -/
def mulPiece (χ : Character S) (n : ℕ) :
    Piece F ℓ S b ε n →ₗ[ℤ_[ℓ]] Piece F ℓ S b ε (n + 1) :=
  (c.chern χ (by push_cast; ring)).postcompOfLinear ℤ_[ℓ] _ (by ring)

/-- The product with the Chern class of a character. -/
def mulSum (χ : Character S) : Module.End ℤ_[ℓ] (⨁ n, Piece F ℓ S b ε n) :=
  DirectSum.toModule ℤ_[ℓ] ℕ _ fun n ↦
    DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) (n + 1) ∘ₗ c.mulPiece χ n

theorem mulSum_lof (χ : Character S) (n : ℕ) (x : Piece F ℓ S b ε n) :
    c.mulSum χ (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) n x) =
      DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) (n + 1) (c.mulPiece χ n x) :=
  DirectSum.toModule_lof ..

theorem mulPiece_mulPiece [IsAlgClosed F] (χ χ' : Character S) (n : ℕ) (x : Piece F ℓ S b ε n) :
    c.mulPiece χ (n + 1) (c.mulPiece χ' n x) = c.mulPiece χ' (n + 1) (c.mulPiece χ n x) := by
  refine (Ext.comp_assoc x _ _ (by ring) rfl (by ring)).trans <|
    .trans ?_ (Ext.comp_assoc x _ _ (by ring) rfl (by ring)).symm
  rw [c.chern_comp_chern χ' χ _ _ rfl]

theorem commute_mulSum [IsAlgClosed F] (χ χ' : Character S) :
    Commute (c.mulSum (b := b) (ε := ε) χ) (c.mulSum χ') := by
  refine DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun x ↦ ?_
  have h (χ χ' : Character S) :
      c.mulSum χ (c.mulSum χ' (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) n x)) =
        DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) (n + 1 + 1)
          (c.mulPiece χ (n + 1) (c.mulPiece χ' n x)) := by
    rw [mulSum_lof, mulSum_lof]
  exact (h χ χ').trans (.trans (congrArg _ (c.mulPiece_mulPiece χ χ' n x)) (h χ' χ).symm)

/-- The product with a power of the Chern class of a character. -/
def powPiece (χ : Character S) (i : ℕ) {n p : ℕ} (hp : n + i = p) :
    Piece F ℓ S b ε n →ₗ[ℤ_[ℓ]] Piece F ℓ S b ε p :=
  (c.pow χ i (by rw [← hp]; push_cast; ring)).postcompOfLinear ℤ_[ℓ] _ (by rw [← hp]; ring)

theorem mulSum_pow_lof (χ : Character S) (i : ℕ) {n p : ℕ} (hp : n + i = p)
    (x : Piece F ℓ S b ε n) :
    (c.mulSum χ ^ i) (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) n x) =
      DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) p (c.powPiece χ i hp x) := by
  induction i generalizing n with
  | zero =>
    obtain rfl : n = p := hp
    exact congrArg (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) n) (c.comp_pow_zero χ x).symm
  | succ i ih =>
    rw [pow_succ, Module.End.mul_apply, mulSum_lof, ih (by lia)]
    exact congrArg (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) p)
      (c.comp_pow_succ χ _ (by lia) _ _ (by lia) (by lia) x).symm

theorem mulSum_pow_apply (χ : Character S) (i : ℕ) {n p : ℕ} (hp : n + i = p)
    (x : ⨁ n, Piece F ℓ S b ε n) : (c.mulSum χ ^ i) x p = c.powPiece χ i hp (x n) := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of m x =>
    refine (congrArg (· p) (c.mulSum_pow_lof χ i rfl x)).trans ?_
    obtain rfl | hm := eq_or_ne m n
    · subst hp
      exact (DirectSum.lof_apply ..).trans (congrArg _ (DirectSum.lof_apply ℤ_[ℓ] m x).symm)
    · exact (DirectSum.of_eq_of_ne _ _ _ (by lia)).trans ((congrArg (c.powPiece χ i hp)
        (DirectSum.of_eq_of_ne _ _ _ hm.symm)).trans (map_zero _)).symm
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hx, hy, map_add]

theorem mulSum_pow_apply_of_lt (χ : Character S) {i p : ℕ} (hp : p < i)
    (x : ⨁ n, Piece F ℓ S b ε n) : (c.mulSum χ ^ i) x p = 0 := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply]
  | of m x =>
    exact (congrArg (· p) (c.mulSum_pow_lof χ i rfl x)).trans
      (DirectSum.of_eq_of_ne _ _ _ (by lia))
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, add_zero]

end ChernClasses

section Pull

variable (F ℓ) {φ : Map S T} (hφ : φ.IsSmooth)

/-- The inverse image in one degree. -/
def pullPiece (b : ℤ) (ε n : ℕ) : Piece F ℓ T b ε n →ₗ[ℤ_[ℓ]] Piece F ℓ S b ε n :=
  extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (regularIso F hφ ℓ) (constantIso F hφ ℓ (b + n)) (2 * n + ε)

/-- The inverse image of the cohomology. -/
def pullSum (b : ℤ) (ε : ℕ) :
    (⨁ n, Piece F ℓ T b ε n) →ₗ[ℤ_[ℓ]] ⨁ n, Piece F ℓ S b ε n :=
  DirectSum.lmap (pullPiece F ℓ hφ b ε)

theorem pullSum_lof (n : ℕ) (x : Piece F ℓ T b ε n) :
    pullSum F ℓ hφ b ε (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ T b ε) n x) =
      DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) n (pullPiece F ℓ hφ b ε n x) :=
  DirectSum.lmap_lof ..

theorem pullSum_pullSum {U : QuotientStack k} {φ : Map T U} {θ : Map S T} (hφ : φ.IsSmooth)
    (hθ : θ.IsSmooth) (x : ⨁ n, Piece F ℓ U b ε n) :
    pullSum F ℓ hθ b ε (pullSum F ℓ hφ b ε x) = pullSum F ℓ (hφ.comp hθ) b ε x :=
  DFinsupp.ext fun n ↦ extMap_extMap ℤ_[ℓ] _ (inverseImageComp F ℓ hθ hφ) (map_regularIso hθ hφ)
    (map_constantIso hθ hφ (b + n)) (x n)

theorem pullSum_eq {φ' : Map S T} (h : φ.Translation φ') (hφ' : φ'.IsSmooth) :
    pullSum F ℓ hφ b ε = pullSum F ℓ hφ' b ε :=
  LinearMap.ext fun x ↦ DFinsupp.ext fun n ↦ h.extMap_eq F hφ hφ' ℓ (b + n) (x n)

variable {F ℓ} in
theorem pullPiece_mulPiece {χ : Character S} {χ' : Character T} (h : ∀ (A : Type) [CommRing A]
    [Algebra k A] (g : S.Group A), χ'.value A (φ.onGroup A g) = χ.value A g) (n : ℕ)
    (x : Piece F ℓ T b ε n) :
    pullPiece F ℓ hφ b ε (n + 1) (c.mulPiece χ' n x) =
      c.mulPiece χ n (pullPiece F ℓ hφ b ε n x) := by
  have key {m m' : ℕ} {b b' : ℤ} (hb : b + 1 = b') (hm : m + 2 = m')
      (x : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf T F ℓ)
        (constantSheaf F ℓ ∅ b) m) :
      extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (regularIso F hφ ℓ) (constantIso F hφ ℓ b') m'
        (x.comp (c.chern χ' hb) hm) = (extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (regularIso F hφ ℓ)
          (constantIso F hφ ℓ b) m x).comp (c.chern χ hb) hm := by
    subst hm
    exact extMap_comp_chern hφ _ c h hb x
  exact key _ (by ring) x

variable {F ℓ} in
theorem pullSum_mulSum {χ : Character S} {χ' : Character T} (h : ∀ (A : Type) [CommRing A]
    [Algebra k A] (g : S.Group A), χ'.value A (φ.onGroup A g) = χ.value A g)
    (x : ⨁ n, Piece F ℓ T b ε n) :
    pullSum F ℓ hφ b ε (c.mulSum χ' x) = c.mulSum χ (pullSum F ℓ hφ b ε x) := by
  refine LinearMap.congr_fun (f := pullSum F ℓ hφ b ε ∘ₗ c.mulSum χ')
    (g := c.mulSum χ ∘ₗ pullSum F ℓ hφ b ε) (DirectSum.linearMap_ext _ fun n ↦
      LinearMap.ext fun x ↦ ?_) x
  change pullSum F ℓ hφ b ε (c.mulSum χ' (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ T b ε) n x)) =
    c.mulSum χ (pullSum F ℓ hφ b ε (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ T b ε) n x))
  rw [c.mulSum_lof, pullSum_lof, pullSum_lof, c.mulSum_lof, pullPiece_mulPiece c hφ h]

theorem bijective_pullSum [IsAlgClosed F] {ι : Type} [Finite ι] (h : φ.IsAffineBundle ι) :
    Function.Bijective (pullSum F ℓ h.isSmooth b ε) := by
  have key (n : ℕ) := bijective_mapExtAddHom_constantSheaf h (regularSheaf T F ℓ) ∅ (b + n)
    (2 * n + ε)
  exact ⟨(DirectSum.lmap_injective _).2 fun n ↦ (injective_extMap_iff ℤ_[ℓ] _).2 (key n).1,
    (DirectSum.lmap_surjective _).2 fun n ↦ (surjective_extMap_iff ℤ_[ℓ] _).2 (key n).2⟩

end Pull

section Split

variable {φ : Map S T} (hφ : φ.IsSmooth) (χ : Character S)

/-- Products with powers, for equal twists and degrees. -/
theorem exists_equiv_of_eq {b₁ b₂ : ℤ} {n₁ n₂ : ℕ} (hb : b₁ = b₂) (hn : n₁ = n₂) :
    ∃ e : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf T F ℓ)
        (constantSheaf F ℓ ∅ b₁) n₁ ≃
      Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf T F ℓ)
        (constantSheaf F ℓ ∅ b₂) n₂,
      ∀ v {i : ℕ} {b' : ℤ} {p : ℕ} (h₁ : b₁ + i = b') (h₂ : b₂ + i = b') (h₃ : n₁ + 2 * i = p)
        (h₄ : n₂ + 2 * i = p), (extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (regularIso F hφ ℓ)
          (constantIso F hφ ℓ b₂) n₂ (e v)).comp (c.pow χ i h₂) h₄ =
        (Ext.mk₀ (regularIso F hφ ℓ).inv).comp ((v.mapExactFunctor (inverseImage hφ ℤ_[ℓ])).comp
          ((Ext.mk₀ (constantIso F hφ ℓ b₁).hom).comp (c.pow χ i h₁) (zero_add _)) h₃)
            (zero_add p) := by
  subst hb hn
  refine ⟨.refl _, fun v i b' p h₁ _ h₃ _ ↦ ?_⟩
  subst h₃
  rw [Equiv.refl_apply, extMap_apply, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc (Ext.mk₀ _) _ _ (zero_add _) rfl (by lia), Ext.comp_assoc_of_second_deg_zero]

theorem bijective_sum_mulSum_pow {m : ℕ} (h : ∀ (b : ℤ) (n : ℕ), IsExtBasis (inverseImage hφ ℤ_[ℓ])
      (fun i : Fin m ↦ c.inverseImagePow χ hφ b i) (regularSheaf T F ℓ) n) (hε : ε ≤ 1) :
    Function.Bijective fun y : Fin m → ⨁ n, Piece F ℓ T b ε n ↦
      ∑ i : Fin m, (c.mulSum χ ^ (i : ℕ)) (pullSum F ℓ hφ b ε (y i)) := by
  let Q (n : ℕ) := {q : Fin m × ℕ // q.2 + (q.1 : ℕ) = n}
  have hinj (n : ℕ) : Function.Injective fun q : Q n ↦ q.1.1 := by
    rintro ⟨⟨i, j⟩, rfl⟩ ⟨⟨i', j'⟩, h⟩ (rfl : i = i')
    exact Subtype.ext (Prod.ext rfl (Nat.add_right_cancel h).symm)
  let (n : ℕ) : Fintype (Q n) := @Fintype.ofFinite _ (.of_injective _ (hinj n))
  refine DirectSum.bijective_of_pieces (δ := Fin.val) (fun n ↦ .mk'
    (fun y ↦ ∑ q : Q n, c.powPiece χ q.1.1 q.2 (pullPiece F ℓ hφ b ε q.1.2 (y q)))
    fun y z ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib])
    (fun y n ↦ (DFinsupp.finsetSum_apply ..).trans ?_) fun n ↦ ?_
  · refine (Fintype.sum_of_injective _ (hinj n) _ _ (fun i hi ↦ ?_) fun q ↦ ?_).symm
    · refine c.mulSum_pow_apply_of_lt χ ?_ _
      by_contra! hn
      exact hi ⟨⟨(i, n - i), Nat.sub_add_cancel hn⟩, rfl⟩
    · exact (c.mulSum_pow_apply χ _ q.2 (pullSum F ℓ hφ b ε (y q.1.1))).symm
  · let σ : {i : Fin m // 2 * (i : ℕ) ≤ 2 * n + ε} ≃ Q n :=
      { toFun i := ⟨(i.1, n - i.1), Nat.sub_add_cancel (by have := i.2; lia)⟩
        invFun q := ⟨q.1.1, by have := q.2; lia⟩
        left_inv _ := rfl
        right_inv _ := hinj n rfl }
    have hn (i : {i : Fin m // 2 * (i : ℕ) ≤ 2 * n + ε}) : (i : ℕ) ≤ n := by have := i.2; lia
    choose e he using fun i : {i : Fin m // 2 * (i : ℕ) ≤ 2 * n + ε} ↦ exists_equiv_of_eq c hφ χ
      (b₁ := b + n - (i : ℕ)) (b₂ := b + (n - (i : ℕ) : ℕ)) (n₁ := 2 * n + ε - 2 * i)
      (n₂ := 2 * (n - i) + ε) (by rw [Nat.cast_sub (hn i), add_sub_assoc]) (by have := hn i; lia)
    exact (h (b + n) (2 * n + ε)).bijective_sum (E := fun q : Q n ↦ Piece F ℓ T b ε q.1.2) σ e
      (extCongr ℤ_[ℓ] (regularIso F hφ ℓ) (.refl _) _).toAddEquiv
      (f := fun q v ↦ c.powPiece χ q.1.1 q.2 (pullPiece F ℓ hφ b ε q.1.2 v)) fun i v ↦
      (he i v (sub_add_cancel _ _) _ (Nat.sub_add_cancel i.2) (by have := (σ i).2; lia)).trans
        (Ext.comp_mk₀_id _).symm

end Split

variable [IsAlgClosed F]

/-- If an index is split off, then the powers of its Chern class are a basis. -/
theorem isExtBasis_of_isSplit {N : ℕ} {W W' : Web N} {f : W'.Hom W} {x : W.Edge} {p : Fin N}
    (h : f.IsSplit x p) (b : ℤ) (n : ℕ) : IsExtBasis (inverseImage (h.isSmooth (k := k)) ℤ_[ℓ])
      (fun i : Fin (Fintype.card {q // W.edge x q = W.edge x p}) ↦
        c.inverseImagePow h.character h.isSmooth b i) (regularSheaf (W.stack k) F ℓ) n :=
  h.isSplitting.isExtBasis c (W.surjective_value_blockBundle k x _) h.isSmooth
    ((W.blockBundle k x _).isExtBasis_projection c b n _)

variable (b) in
/-- The cohomology in the degrees of one parity, as modules with the classes of characters. -/
def ChernClasses.flagTheory (hε : ε ≤ 1) : FlagTheory.{w} k ℤ_[ℓ] where
  H S := ⨁ n, Piece F ℓ S b ε n
  pull hφ := pullSum F ℓ hφ b ε
  mul χ := c.mulSum χ
  commute := c.commute_mulSum
  pull_pull := pullSum_pullSum F ℓ
  pull_mul hφ _ _ h := pullSum_mulSum c hφ h
  pull_eq h hφ hφ' := pullSum_eq F ℓ hφ h hφ'
  bijective_pull := bijective_pullSum F ℓ
  bijective_split h := by
    have := bijective_sum_mulSum_pow c (b := b) (ε := ε) h.isSmooth h.character
      (isExtBasis_of_isSplit c h) hε
    rwa [Fintype.card_subtype] at this

end QuotientStack

end WebsterWilliamson
