import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.SupportImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ThomClass
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LinearStack

/-!
# Direct images for the common zeros of coordinates

Let a smooth map to a sum of line bundles be given on a quotient stack, and let an open substack
contain the common zeros of the coordinates. Then the cohomology of the open substack has a direct
image in that of the quotient stack: the restriction to the common zeros, followed by the product
with the Thom class.

## Main definitions

* `WebsterWilliamson.QuotientStack.OpenPart.Coordinates`: such maps to sums of line bundles.
* `WebsterWilliamson.QuotientStack.ChernClasses.gysinSum`: the direct image.

## Main results

* `WebsterWilliamson.QuotientStack.ChernClasses.gysinSum_pullSum`: the direct image of a
  restriction.
* `WebsterWilliamson.QuotientStack.ChernClasses.gysinSum_mulSum`: products with Chern classes.
* `WebsterWilliamson.QuotientStack.ChernClasses.pullSum_gysinSum`: inverse images.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology
open scoped DirectSum

noncomputable section

namespace WebsterWilliamson.QuotientStack

section Coordinates

variable {k : Type} [CommRing k] {S : QuotientStack k}

/-- A smooth map to a sum of line bundles, such that the common zeros of the coordinates belong to
an open substack. -/
structure OpenPart.Coordinates (U : OpenPart S) (m : ℕ) where
  /-- The quotient stack with the characters of the coordinates. -/
  base : QuotientStack k
  /-- The characters of the coordinates. -/
  weight : Fin m → Character base
  /-- The map to the sum of line bundles. -/
  map : Map S (lineSum weight)
  isSmooth_map : map.IsSmooth
  mem {L : Type} [Field L] [Algebra k L] (x : S.Points L)
    (hx : ∀ i, (lineSum.coordinate weight i).value (map.onPoints x) = 0) : x ∈ U.1 L

namespace OpenPart.Coordinates

variable {U : OpenPart S} {m : ℕ} (D : U.Coordinates m)

/-- The coordinates, as semi-invariant functions. -/
def zeros : Set (SemiInvariant S) :=
  Set.range fun i ↦ (lineSum.coordinate D.weight i).pullback D.map

/-- The inverse images of characters. -/
def inflate (ψ : Character D.base) : Character S :=
  (ψ.pullback (lineSum.projection D.weight)).pullback D.map

theorem isPreimage_map : D.map.IsPreimage (Set.range (lineSum.coordinate D.weight)) D.zeros :=
  fun A _ _ x I ↦ by simp only [zeros, Set.forall_mem_range]; rfl

theorem containsZeros : U.ContainsZeros D.zeros :=
  fun _ _ _ x hx ↦ D.mem x fun i ↦ hx _ ⟨i, rfl⟩

end OpenPart.Coordinates

end Coordinates

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S : QuotientStack k} {U : OpenPart S} {m : ℕ} (D : U.Coordinates m)

namespace ChernClasses

/-- The Thom class of the coordinates. -/
def zerosClass {b b' : ℤ} (h : b + m = b') : Ext (C := Sheaf (etaleTopology S F)
    (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ D.zeros b) (constantSheaf F ℓ ∅ b') (2 * m) :=
  locusTwistMap D.isSmooth_map D.isPreimage_map (.empty D.map) b b' (2 * m) (c.thom D.weight h)

/-- The direct image in one degree. -/
def gysinPiece (b : ℤ) (ε : ℕ) {n p : ℕ} (h : n + m = p) :
    Piece F ℓ (Weil.openSubstack U) b ε n →ₗ[ℤ_[ℓ]] Piece F ℓ S b ε p :=
  supportImage D.containsZeros (regularIso F U.isSmooth_inclusion ℓ)
    (c.zerosClass D (by rw [← h]; push_cast; ring)) (by rw [← h]; ring)

/-- The direct image of the cohomology of the open substack. -/
def gysinSum (b : ℤ) (ε : ℕ) : (⨁ n, Piece F ℓ (Weil.openSubstack U) b ε n) →ₗ[ℤ_[ℓ]]
    ⨁ n, Piece F ℓ S b ε n :=
  DirectSum.toModule ℤ_[ℓ] ℕ _ fun n ↦
    DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) (n + m) ∘ₗ c.gysinPiece D b ε rfl

theorem gysinSum_lof (b : ℤ) (ε : ℕ) {n p : ℕ} (h : n + m = p)
    (x : Piece F ℓ (Weil.openSubstack U) b ε n) :
    c.gysinSum D b ε (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ (Weil.openSubstack U) b ε) n x) =
      DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) p (c.gysinPiece D b ε h x) := by
  subst h
  exact DirectSum.toModule_lof ..

omit [IsAlgClosed F] in
theorem euler_succ {b b₁ b' : ℤ} (χ : Fin (m + 1) → Character S) (h : b + (m + 1 : ℕ) = b')
    (h₁ : b + m = b₁) (h₂ : b₁ + 1 = b') : c.euler χ h =
      (c.euler (χ ∘ Fin.castSucc) h₁).comp (c.chern (χ (Fin.last m)) h₂) rfl := by
  obtain rfl := eq_sub_of_add_eq h₂
  rfl

variable {b : ℤ} {ε : ℕ}

/-- The product with the Euler class. -/
def eulerPiece (χ : Fin m → Character S) {n p : ℕ} (hp : n + m = p) :
    Piece F ℓ S b ε n →ₗ[ℤ_[ℓ]] Piece F ℓ S b ε p :=
  (c.euler χ (by rw [← hp]; push_cast; ring)).postcompOfLinear ℤ_[ℓ] _ (by rw [← hp]; ring)

omit [IsAlgClosed F] in
theorem eulerPiece_zero (χ : Fin 0 → Character S) {n : ℕ} (x : Piece F ℓ S b ε n) :
    c.eulerPiece χ (add_zero n) x = x :=
  Ext.comp_mk₀_id x

omit [IsAlgClosed F] in
theorem eulerPiece_succ (χ : Fin (m + 1) → Character S) {n p : ℕ} (hp : n + m = p)
    (x : Piece F ℓ S b ε n) : c.eulerPiece χ (congrArg (· + 1) hp) x =
      c.mulPiece (χ (Fin.last m)) p (c.eulerPiece (χ ∘ Fin.castSucc) hp x) := by
  have hn : 2 * n + ε + 2 * (m + 1) = 2 * (p + 1) + ε := by lia
  have h := c.euler_succ (b := b + n) (b' := b + (p + 1 : ℕ)) χ (by rw [← hp]; push_cast; ring)
    (by rw [← hp]; push_cast; ring : b + n + m = b + p) (by push_cast; ring)
  exact (congrArg (Ext.comp x · hn) h).trans (Ext.comp_assoc x _ _ (by lia) rfl hn).symm

omit [IsAlgClosed F] in
/-- The product with the Euler class is the product with the Chern classes. -/
theorem lof_eulerPiece {A : Type*} [CommMonoid A]
    (φ : A →* Module.End ℤ_[ℓ] (⨁ n, Piece F ℓ S b ε n)) (a : Fin m → A) {χ : Fin m → Character S}
    (h : ∀ i, φ (a i) = c.mulSum (χ i)) {n p : ℕ} (hp : n + m = p) (x : Piece F ℓ S b ε n) :
    DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) p (c.eulerPiece χ hp x) =
      φ (∏ i, a i) (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) n x) := by
  induction m generalizing p with
  | zero =>
    subst hp
    rw [Finset.univ_eq_empty, Finset.prod_empty, map_one]
    exact congrArg _ (c.eulerPiece_zero χ x)
  | succ m ih =>
    subst hp
    refine (congrArg _ (c.eulerPiece_succ χ rfl x)).trans ?_
    rw [Fin.prod_univ_castSucc, mul_comm, map_mul, Module.End.mul_apply, h,
      ← ih (fun i ↦ a i.castSucc) (fun i ↦ h i.castSucc) rfl, mulSum_lof]
    rfl

/-- The restriction of the Thom class is the Euler class. -/
theorem comp_zerosClass {b b' : ℤ} (h : b + m = b') :
    (Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset _) b)).comp (c.zerosClass D h)
      (zero_add _) = c.euler (D.inflate ∘ D.weight) h := by
  refine (comp_locusTwistMap D.isSmooth_map D.isPreimage_map _).trans ?_
  rw [comp_thom, twistMap_euler]
  rfl

/-- The direct image of a restriction is the product with the Euler class. -/
theorem gysinPiece_pullPiece {n p : ℕ} (h : n + m = p) (x : Piece F ℓ S b ε n) :
    c.gysinPiece D b ε h (pullPiece F ℓ U.isSmooth_inclusion b ε n x) =
      c.eulerPiece (D.inflate ∘ D.weight) h x := by
  refine (supportImage_extMap D.containsZeros _).trans ?_
  exact congrArg (Ext.comp x · _) (c.comp_zerosClass D _)

/-- The direct image of a restriction is the product with the Chern classes of the coordinates. -/
theorem gysinSum_pullSum {A : Type*} [CommMonoid A]
    (φ : A →* Module.End ℤ_[ℓ] (⨁ n, Piece F ℓ S b ε n)) {a : Fin m → A}
    (h : ∀ i, φ (a i) = c.mulSum (D.inflate (D.weight i))) (x : ⨁ n, Piece F ℓ S b ε n) :
    c.gysinSum D b ε (pullSum F ℓ U.isSmooth_inclusion b ε x) = φ (∏ i, a i) x := by
  refine LinearMap.congr_fun (f := c.gysinSum D b ε ∘ₗ pullSum F ℓ U.isSmooth_inclusion b ε)
    (DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun x ↦ ?_) x
  refine (congrArg (c.gysinSum D b ε) (pullSum_lof F ℓ U.isSmooth_inclusion n x)).trans ?_
  rw [c.gysinSum_lof D b ε rfl, gysinPiece_pullPiece,
    c.lof_eulerPiece φ a (χ := D.inflate ∘ D.weight) h]
  rfl

theorem commutes_zerosClass (ψ : Character D.base) {a a' b b' : ℤ} (h : b + m = b')
    (h' : a + m = a') : c.Commutes (D.inflate ψ) (c.zerosClass D h) (c.zerosClass D h') :=
  (c.commutes_thom D.weight h ψ h').locusTwistMap D.isSmooth_map D.isPreimage_map

theorem gysinPiece_mulPiece (ψ : Character D.base) {n p : ℕ} (h : n + m = p)
    (h' : n + 1 + m = p + 1) (y : Piece F ℓ (Weil.openSubstack U) b ε n) :
    c.gysinPiece D b ε h' (c.mulPiece ((D.inflate ψ).pullback U.inclusion) n y) =
      c.mulPiece (D.inflate ψ) p (c.gysinPiece D b ε h y) := by
  have h₁ : b + n + 1 = b + (n + 1 : ℕ) := by push_cast; ring
  have h₂ : b + p + 1 = b + (p + 1 : ℕ) := by push_cast; ring
  obtain ⟨γ, hγ⟩ := (bijective_comp_constantRestriction (F := F) D.zeros (b + n) (b + (n + 1 : ℕ))
    2).2 ((c.chern (D.inflate ψ) h₁).comp (Ext.mk₀ (constantRestriction F ℓ (Set.empty_subset _) _))
      (add_zero 2))
  have key := supportImage_comp_of_comp_eq D.containsZeros
    (e := regularIso F U.isSmooth_inclusion ℓ) (m := 2 * n + ε) (n := 2 * p + ε)
    (r := 2 * (n + 1) + ε) (t := 2 * (p + 1) + ε) (h := by rw [← h]; ring) hγ rfl
    (c.commutes_zerosClass D ψ (by rw [← h]; push_cast; ring) (by rw [← h]; push_cast; ring) h₁ h₂ _
      rfl (by ring) γ hγ) (by ring) (by rw [← h]; ring) (by ring) y
  rw [twistMap_chern_one c U.isSmooth_inclusion h₁] at key
  exact key

/-- The direct image of a product with a Chern class. -/
theorem gysinSum_mulSum (ψ : Character D.base) (y : ⨁ n, Piece F ℓ (Weil.openSubstack U) b ε n) :
    c.gysinSum D b ε (c.mulSum ((D.inflate ψ).pullback U.inclusion) y) =
      c.mulSum (D.inflate ψ) (c.gysinSum D b ε y) := by
  refine LinearMap.congr_fun (f := c.gysinSum D b ε ∘ₗ c.mulSum _)
    (g := c.mulSum (D.inflate ψ) ∘ₗ c.gysinSum D b ε)
      (DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun y ↦ ?_) y
  refine (congrArg (c.gysinSum D b ε) (c.mulSum_lof _ n y)).trans (.trans ?_
    (congrArg (c.mulSum _) (c.gysinSum_lof D b ε rfl y)).symm)
  rw [c.gysinSum_lof D b ε (p := n + m + 1) (by ring), mulSum_lof, c.gysinPiece_mulPiece D ψ rfl]

section Naturality

variable {S' : QuotientStack k} {U' : OpenPart S'} (D' : U'.Coordinates m) {φ : Map S' S}
  (hφ : φ.IsSmooth) {θ : Map (Weil.openSubstack U') (Weil.openSubstack U)} (hθ : θ.IsSmooth)
  (hc : U.inclusion.comp θ = φ.comp U'.inclusion) {β : Map D'.base D.base} (hβ : β.IsSmooth)
  (hw : ∀ i, (D.weight i).pullback β = D'.weight i)
  (hD : (lineSum.map β hw).comp D'.map = D.map.comp φ)

include hD in
omit [Fintype k] in
theorem isPreimage_zeros : φ.IsPreimage D.zeros D'.zeros := by
  intro A _ _ x I
  have h (i : Fin m) : (lineSum.coordinate D.weight i).value (D.map.onPoints (φ.onPoints x)) =
      (lineSum.coordinate D'.weight i).value (D'.map.onPoints x) :=
    congrArg (fun σ : Map S' (lineSum D.weight) ↦ (lineSum.coordinate D.weight i).value
      (σ.onPoints x)) hD.symm
  simp only [OpenPart.Coordinates.zeros, Set.forall_mem_range]
  exact forall_congr' fun i ↦ iff_of_eq (congrArg (· ∈ I) (h i))

include hβ in
/-- The inverse image of the Thom class of coordinates. -/
theorem locusTwistMap_zerosClass {b b' : ℤ} (h : b + m = b') :
    locusTwistMap hφ (isPreimage_zeros D D' hw hD) (.empty φ) b b' (2 * m) (c.zerosClass D h) =
      c.zerosClass D' h := by
  have h₁ : (D.map.comp φ).IsPreimage (Set.range (lineSum.coordinate D.weight)) D'.zeros :=
    D.isPreimage_map.comp (isPreimage_zeros D D' hw hD)
  refine (locusTwistMap_locusTwistMap hφ D.isSmooth_map D.isPreimage_map (.empty _)
    (isPreimage_zeros D D' hw hD) (.empty _) (D.isSmooth_map.comp hφ) rfl h₁ (.empty _) _).trans ?_
  refine (locusTwistMap_locusTwistMap D'.isSmooth_map (lineSum.isSmooth_map β hw hβ)
    (lineSum.isPreimage_map hw) (.empty _) D'.isPreimage_map (.empty _) (D.isSmooth_map.comp hφ) hD
      h₁ (.empty _) _).symm.trans ?_
  rw [c.locusTwistMap_thom D'.weight h hβ hw]
  rfl

omit [IsAlgClosed F] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
theorem map_regularIso_compIso {R T : QuotientStack k} {ρ : Map S T} (hρ : ρ.IsSmooth)
    {π : Map R S} (hπ : π.IsSmooth) {ψ : Map R T} (hψ : ψ.IsSmooth) (h : ρ.comp π = ψ) :
    (inverseImage hπ ℤ_[ℓ]).map (regularIso F hρ ℓ).hom ≫ (regularIso F hπ ℓ).hom =
      (Classes.compIso F ℓ @hπ @hρ @hψ h).hom.app (regularSheaf T F ℓ) ≫
        (regularIso F hψ ℓ).hom := by
  subst h
  rfl

include hβ hc hD in
/-- The direct image is natural. -/
theorem pullPiece_gysinPiece {n p : ℕ} (h : n + m = p)
    (y : Piece F ℓ (Weil.openSubstack U) b ε n) :
    pullPiece F ℓ hφ b ε p (c.gysinPiece D b ε h y) =
      c.gysinPiece D' b ε h (pullPiece F ℓ hθ b ε n y) := by
  have hψ : (φ.comp U'.inclusion).IsSmooth := hφ.comp U'.isSmooth_inclusion
  refine (extMap_supportImage D.containsZeros hφ hθ (isPreimage_zeros D D' hw hD) D'.containsZeros
    hψ rfl hc (map_regularIso_compIso hφ U'.isSmooth_inclusion hψ rfl)
      (map_regularIso_compIso U.isSmooth_inclusion hθ hψ hc) _ _ y).trans ?_
  rw [c.locusTwistMap_zerosClass D D' hφ hβ hw hD]
  rfl

include hβ hc hD in
/-- The direct image is natural. -/
theorem pullSum_gysinSum (y : ⨁ n, Piece F ℓ (Weil.openSubstack U) b ε n) :
    pullSum F ℓ hφ b ε (c.gysinSum D b ε y) = c.gysinSum D' b ε (pullSum F ℓ hθ b ε y) := by
  refine LinearMap.congr_fun (f := pullSum F ℓ hφ b ε ∘ₗ c.gysinSum D b ε)
    (g := c.gysinSum D' b ε ∘ₗ pullSum F ℓ hθ b ε)
      (DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun y ↦ ?_) y
  refine (congrArg (pullSum F ℓ hφ b ε) (c.gysinSum_lof D b ε rfl y)).trans (.trans ?_
    (congrArg (c.gysinSum D' b ε) (pullSum_lof F ℓ hθ n y)).symm)
  rw [pullSum_lof, c.gysinSum_lof D' b ε rfl, c.pullPiece_gysinPiece D D' hφ hθ hc hβ hw hD]

end Naturality

end ChernClasses

end WebsterWilliamson.QuotientStack
