import Canon.AlgebraicGeometry.AffineGrassmannian.Metaplectic
import Canon.AlgebraicGeometry.AffineGrassmannian.Metaplectic.Sanity
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Category.ModuleCat.Colimits

noncomputable section

open CategoryTheory MonoidalCategory HopfAlgebra AlgebraicGeometry
open scoped TensorProduct
open AlgebraicGeometry.BeilinsonDrinfeld

namespace NT.Witnesses.AlgebraicGeometry.AffineGrassmannian.Metaplectic

/-- The coordinate ring `ℚ[T, T⁻¹]` of `𝔾_m`. -/
abbrev Hm : Type := LaurentPolynomial ℚ

/-- The coordinate `T`. -/
abbrev Tc : Hm := LaurentPolynomial.T 1

/-- `Gr_{𝔾_m}/G(O)` on `ℚ`-points. -/
abbrev GrStack : Type := ActionCategory (ArcGroup ℚ Hm ℚ) (AffineGrassmannian ℚ Hm ℚ)

/-- `T` is group-like: `(f * g)(T) = f(T) g(T)`. -/
theorem convMul_T {R : Type} [CommRing R] [Algebra ℚ R] (f g : WithConv (Hm →ₐ[ℚ] R)) :
    (f * g).ofConv Tc = f.ofConv Tc * g.ofConv Tc := by
  have h : Coalgebra.comul (R := ℚ) Tc = Tc ⊗ₜ[ℚ] Tc := by
    simp
  rw [AlgHom.convMul_apply, h, Algebra.TensorProduct.lift_tmul]

/-- `1(T) = ε(T) = 1`. -/
theorem one_T {R : Type} [CommRing R] [Algebra ℚ R] :
    (1 : WithConv (Hm →ₐ[ℚ] R)).ofConv Tc = 1 := by
  rw [AlgHom.convOne_apply]
  simp

/-- `g(T)` is a unit of `ℚ((t))`. -/
theorem T_ne_zero (g : LoopGroup ℚ Hm ℚ) : g.val.ofConv Tc ≠ 0 := fun h => by
  have := (convMul_T g.val g⁻¹.val).symm
  rw [h, zero_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_T] at this
  exact one_ne_zero this.symm

/-- The valuation `ord g(T)` of a point of `G(K) = ℚ((t))ˣ`. -/
def ord : LoopGroup ℚ Hm ℚ →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (g.val.ofConv Tc).order
  map_one' := by simp
  map_mul' a b := by
    rw [Units.val_mul, convMul_T, HahnSeries.order_mul (T_ne_zero a) (T_ne_zero b)]; rfl

/-- The leading coefficient `lc g(T)` of a point of `G(K) = ℚ((t))ˣ` (`a(0)` on `G(O)`). -/
def lc : LoopGroup ℚ Hm ℚ →* ℚˣ where
  toFun g := Units.mk0 (g.val.ofConv Tc).leadingCoeff (HahnSeries.leadingCoeff_ne_zero.2
    (T_ne_zero g))
  map_one' := by ext; simp [one_T]
  map_mul' a b := by
    ext
    simp only [Units.val_mul, convMul_T, HahnSeries.leadingCoeff_mul, Units.val_mk0]

/-- Power series have order `≥ 0`. -/
theorem order_coe_nonneg (p : PowerSeries ℚ) (hp : (p : LaurentSeries ℚ) ≠ 0) :
    0 ≤ (p : LaurentSeries ℚ).order := by
  by_contra h
  exact hp (HahnSeries.coeff_order_eq_zero.1 (by rw [PowerSeries.coeff_coe, if_pos (not_le.1 h)]))

/-- `ord` vanishes on `G(O)`. -/
theorem ord_arc (a : ArcGroup ℚ Hm ℚ) : ord (ArcGroup.toLoopGroup ℚ Hm ℚ a) = 1 := by
  have key : ∀ b : ArcGroup ℚ Hm ℚ, 0 ≤ (ord (ArcGroup.toLoopGroup ℚ Hm ℚ b)).toAdd := fun b =>
    order_coe_nonneg _ (T_ne_zero (ArcGroup.toLoopGroup ℚ Hm ℚ b))
  have h := congrArg Multiplicative.toAdd (map_mul ord (ArcGroup.toLoopGroup ℚ Hm ℚ a)
    (ArcGroup.toLoopGroup ℚ Hm ℚ a⁻¹))
  rw [← map_mul, mul_inv_cancel, map_one, map_one, toAdd_mul] at h
  have h1 := key a
  have h2 := key a⁻¹
  apply Multiplicative.toAdd.injective
  simp only [toAdd_one] at h ⊢
  omega

/-- `ord` on `Gr = G(K)/G(O)`. -/
def grOrd : AffineGrassmannian ℚ Hm ℚ → ℤ :=
  Quotient.lift (fun g => (ord g).toAdd) fun a b h => by
    obtain ⟨c, hc⟩ := QuotientGroup.leftRel_apply.mp h
    have := congrArg (fun g => (ord g).toAdd) hc
    simp only [ord_arc, map_mul, map_inv, toAdd_one, toAdd_mul, toAdd_inv] at this
    omega

/-- `ord (g y) = ord g + ord y` for `g ∈ G(K)`. -/
theorem grOrd_smul_loop (g : LoopGroup ℚ Hm ℚ) (y : AffineGrassmannian ℚ Hm ℚ) :
    grOrd (g • y) = (ord g).toAdd + grOrd y := by
  refine QuotientGroup.induction_on y fun a => ?_
  change (ord (g * a)).toAdd = (ord g).toAdd + (ord a).toAdd
  rw [map_mul, toAdd_mul]

/-- `ord` is `G(O)`-invariant on `Gr`. -/
theorem grOrd_smul (g : ArcGroup ℚ Hm ℚ) (y : AffineGrassmannian ℚ Hm ℚ) :
    grOrd (g • y) = grOrd y := by
  change grOrd (ArcGroup.toLoopGroup ℚ Hm ℚ g • y) = grOrd y
  rw [grOrd_smul_loop, ord_arc, toAdd_one, zero_add]

theorem grOrd_one : grOrd (QuotientGroup.mk 1) = 0 := by
  change (ord 1).toAdd = 0
  rw [map_one, toAdd_one]

open Classical in
/-- A family on `S ⊆ ℚ` extended by `1`. -/
def ext1 (S : Set ℚ) (f : S → ℚˣ) : ℚ → ℚˣ :=
  fun s => if h : s ∈ S then f ⟨s, h⟩ else 1

theorem ext1_mulSupport (S : Set ℚ) (f : S → ℚˣ) : Function.mulSupport (ext1 S f) ⊆ S :=
  fun s hs => by
    by_contra h
    exact hs (by simp [ext1, h])

/-- The character `g ↦ ∏_{s ∈ S} lc(g_s)^{2 e_s}` of `G(K)^S`, for `S` finite. -/
def pairChar (S : Set ℚ) (hS : S.Finite) (e : S → ℤ) : (S → LoopGroup ℚ Hm ℚ) →* ℚˣ where
  toFun g := ∏ᶠ s, ext1 S (fun t => lc (g t) ^ (2 * e t)) s
  map_one' := by
    refine (finprod_congr fun s => ?_).trans finprod_one
    by_cases h : s ∈ S <;> simp [ext1, h]
  map_mul' g g' := by
    rw [← finprod_mul_distrib (hS.subset (ext1_mulSupport _ _))
      (hS.subset (ext1_mulSupport _ _))]
    refine finprod_congr fun s => ?_
    by_cases h : s ∈ S <;> simp [ext1, h, mul_zpow]

/-- The exponent `ord a_s - ord b_s` of a pair. -/
def pairExp (S : Set ℚ) (c : S → AffineGrassmannian ℚ Hm ℚ × AffineGrassmannian ℚ Hm ℚ) :
    S → ℤ :=
  fun s => grOrd (c s).1 - grOrd (c s).2

theorem pairExp_smul (S : Set ℚ) (g : S → LoopGroup ℚ Hm ℚ)
    (c : S → AffineGrassmannian ℚ Hm ℚ × AffineGrassmannian ℚ Hm ℚ) :
    pairExp S (g • c) = pairExp S c := by
  funext s
  change grOrd (g s • (c s).1) - grOrd (g s • (c s).2) = _
  rw [grOrd_smul_loop, grOrd_smul_loop]
  simp only [pairExp]
  ring

theorem pairChar_apply (S : Set ℚ) (hS : S.Finite) (e : S → ℤ) (g : S → LoopGroup ℚ Hm ℚ) :
    pairChar S hS e g = ∏ᶠ s, ext1 S (fun t => lc (g t) ^ (2 * e t)) s := rfl

/-- Restriction to `T = S` (as sets, e.g. along a surjection) does not change the character. -/
theorem pairChar_restrict {S T : Set ℚ} (hST : T ⊆ S) (hTS : S ⊆ T) (hS : S.Finite)
    (hT : T.Finite) (e : S → ℤ) (g : S → LoopGroup ℚ Hm ℚ) :
    pairChar T hT (fun t => e (Set.inclusion hST t)) (fun t => g (Set.inclusion hST t)) =
      pairChar S hS e g := by
  refine finprod_congr fun s => ?_
  by_cases h : s ∈ S
  · simp only [ext1, h, hTS h, dite_true]
  · have h' : s ∉ T := fun h' => h (hST h')
    simp only [ext1, h, h', dite_false]

/-- `(∏_j a^{2(g_j - g_{j+1})}) = a^{2(g_0 - g_n)}`. -/
theorem prod_telescope (a : ℚˣ) : ∀ {n : ℕ} (g : Fin (n + 1) → ℤ),
    ∏ j : Fin n, a ^ (2 * (g j.castSucc - g j.succ)) = a ^ (2 * (g 0 - g (Fin.last n)))
  | 0, g => by simp
  | n + 1, g => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.succ_castSucc]
    rw [prod_telescope a (fun j => g j.castSucc), ← zpow_add]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    congr 1
    ring

section Convolution

variable {I : Type} [Fintype I] (x : I → ℚ) {n : ℕ} (p : I → Fin n)

/-- The scalar by which `f` acts on `κ_j^*B_{I_j}`. -/
def stepScalar {c c' : ChainStack ℚ Hm x p} (f : c ⟶ c') (j : Fin n) : ℚˣ :=
  pairChar _ (Set.finite_range _) (pairExp _ ((chainPair ℚ Hm x p
    (T := Set.range fun i : {i // p i = j} => x i) (fun _ ⟨i, hi⟩ => ⟨i.1, hi⟩) j.castSucc
      j.succ).obj c).back) ((chainPair ℚ Hm x p (T := Set.range fun i : {i // p i = j} => x i)
        (fun _ ⟨i, hi⟩ => ⟨i.1, hi⟩) j.castSucc j.succ).map f).1

theorem step_aux {B B' : ModuleCat.{0} ℚ} (u : 𝟙_ _ ⟶ B) (u' : 𝟙_ _ ⟶ B') (g : B ⟶ B')
    (b P : ℚ) (h : u ≫ g = P • u') :
    (u ≫ (λ_ B).inv) ≫ ((b • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ⊗ₘ g) = (b * P) • (u' ≫ (λ_ B').inv) := by
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, Category.assoc, ← leftUnitor_inv_naturality,
    ← Category.assoc, h, Linear.smul_comp, smul_smul]

/-- The scalar identity behind convolution: the exponents telescope. -/
theorem stepScalar_prod {c c' : ChainStack ℚ Hm x p} (f : c ⟶ c') :
    ((List.finRange n).map (stepScalar x p f)).prod =
      pairChar _ (Set.finite_range x) (pairExp _ ((chainPair ℚ Hm x p subset_rfl 0
        (Fin.last n)).obj c).back) ((chainPair ℚ Hm x p subset_rfl 0 (Fin.last n)).map f).1 := by
  rw [← List.ofFn_eq_map, List.prod_ofFn]
  simp only [stepScalar, pairChar_apply]
  rw [prod_finprod_comm _ _ fun j _ => (Set.finite_range _).subset (ext1_mulSupport _ _)]
  refine finprod_congr fun s => ?_
  by_cases hs : s ∈ Set.range x
  · have key : ∀ j : Fin n, ext1 (Set.range fun i : {i // p i = j} => x i) (fun t =>
        lc (((chainPair ℚ Hm x p (T := Set.range fun i : {i // p i = j} => x i)
          (fun _ ⟨i, hi⟩ => ⟨i.1, hi⟩) j.castSucc j.succ).map f).1 t) ^ ((2 : ℤ) * pairExp _
            ((chainPair ℚ Hm x p (T := Set.range fun i : {i // p i = j} => x i)
              (fun _ ⟨i, hi⟩ => ⟨i.1, hi⟩) j.castSucc j.succ).obj c).back t)) s =
        lc (f.hom.1 ⟨s, hs⟩) ^ ((2 : ℤ) * (grOrd (c.obj.back ⟨s, hs⟩
          j.castSucc) - grOrd (c.obj.back ⟨s, hs⟩ j.succ))) := by
      intro j
      by_cases ht : s ∈ Set.range fun i : {i // p i = j} => x i
      · simp only [ext1, ht, dite_true]
        rfl
      · simp only [ext1, ht, dite_false]
        have h0 := c.property ⟨s, hs⟩ j fun ⟨i, hi, hxi⟩ => ht ⟨⟨i, hi⟩, hxi⟩
        rw [h0, sub_self, mul_zero, zpow_zero]
    refine (Finset.prod_congr rfl fun j _ => key j).trans ?_
    simp only [ext1, hs, dite_true]
    exact prod_telescope _ (fun a => grOrd (c.obj.back ⟨s, hs⟩ a))
  · simp only [ext1, hs, dite_false]
    refine Finset.prod_eq_one fun j _ => ?_
    have ht : s ∉ Set.range fun i : {i // p i = j} => x i := fun ⟨i, hi⟩ => hs ⟨i.1, hi⟩
    simp only [ht, dite_false]

/-- The canonical `ℚ ≅ ℚ ⊗ (ℚ ⊗ ⋯ ⊗ ℚ)`. -/
def unitFoldr : ∀ l : List (Fin n),
    𝟙_ (ModuleCat.{0} ℚ) ≅ l.foldr (fun _ X => 𝟙_ (ModuleCat.{0} ℚ) ⊗ X) (𝟙_ _)
  | [] => Iso.refl _
  | _ :: l => unitFoldr l ≪≫ (λ_ _).symm

theorem unit_aux {B B' : ModuleCat.{0} ℚ} (u : 𝟙_ _ ⟶ B) (v : B ⟶ B') (w : 𝟙_ _ ⟶ B')
    (h : u ≫ v = w) : (u ≫ (λ_ B).inv) ≫ (𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ⊗ₘ v) = w ≫ (λ_ B').inv := by
  rw [id_tensorHom, Category.assoc, ← leftUnitor_inv_naturality, ← Category.assoc, h]

/-- `(⊗_{j ∈ l} G_j)(c) ≅ ⊗_{j ∈ l} G_j(c)` for functors to a monoidal category. -/
def foldrObjIso {ι 𝒳 D : Type*} [Category 𝒳] [Category D]
    [MonoidalCategory D] (G : ι → 𝒳 ⥤ D) (c : 𝒳) : ∀ l : List ι,
    (l.foldr (fun j F => G j ⊗ F) (𝟙_ _)).obj c ≅ l.foldr (fun j X => (G j).obj c ⊗ X) (𝟙_ D)
  | [] => Iso.refl _
  | _ :: l => tensorIso (Iso.refl _) (foldrObjIso G c l)

end Convolution

/-- `⊗_{j ∈ l} X_j ≅ ⊗_{j ∈ l} Y_j` from `X_j ≅ Y_j`. -/
def foldrMapIso {ι D : Type*} [Category D] [MonoidalCategory D]
    {X Y : ι → D} (e : ∀ j, X j ≅ Y j) : ∀ l : List ι,
    l.foldr (fun j Z => X j ⊗ Z) (𝟙_ D) ≅ l.foldr (fun j Z => Y j ⊗ Z) (𝟙_ D)
  | [] => Iso.refl _
  | j :: l => tensorIso (e j) (foldrMapIso e l)

theorem foldrMapIso_hom_id {ι D : Type*} [Category D] [MonoidalCategory D] {X : ι → D}
    (e : ∀ j, X j ≅ X j) (he : ∀ j, (e j).hom = 𝟙 _) :
    ∀ l : List ι, (foldrMapIso e l).hom = 𝟙 _
  | [] => rfl
  | j :: l => by
    change (e j).hom ⊗ₘ (foldrMapIso e l).hom = _
    rw [he, foldrMapIso_hom_id e he l, id_tensorHom_id]
    rfl

/-- The characters of the two steps of a chain `(y₀, y₁, y₂)` multiply to that of `(y₀, y₂)`. -/
theorem pairChar_split {S S₁ S₂ : Set ℚ} (hS : S.Finite) (h₁ : S₁.Finite) (h₂ : S₂.Finite)
    (i₁ : S₁ ⊆ S) (i₂ : S₂ ⊆ S) (g : S → LoopGroup ℚ Hm ℚ)
    (y : S → Fin 3 → AffineGrassmannian ℚ Hm ℚ)
    (hy₁ : ∀ s : S, s.1 ∉ S₁ → y s 0 = y s 1) (hy₂ : ∀ s : S, s.1 ∉ S₂ → y s 1 = y s 2) :
    pairChar S hS (fun s => grOrd (y s 0) - grOrd (y s 2)) g =
      pairChar S₁ h₁ (fun s => grOrd (y ⟨s.1, i₁ s.2⟩ 0) - grOrd (y ⟨s.1, i₁ s.2⟩ 1))
        (fun s => g ⟨s.1, i₁ s.2⟩) *
      pairChar S₂ h₂ (fun s => grOrd (y ⟨s.1, i₂ s.2⟩ 1) - grOrd (y ⟨s.1, i₂ s.2⟩ 2))
        (fun s => g ⟨s.1, i₂ s.2⟩) := by
  simp only [pairChar_apply]
  rw [← finprod_mul_distrib (h₁.subset (ext1_mulSupport _ _))
    (h₂.subset (ext1_mulSupport _ _))]
  refine finprod_congr fun s => ?_
  by_cases hs : s ∈ S
  · by_cases t₁ : s ∈ S₁
    · by_cases t₂ : s ∈ S₂
      · simp only [ext1, hs, t₁, t₂, dite_true]
        rw [← zpow_add, ← mul_add, sub_add_sub_cancel]
      · simp only [ext1, hs, t₁, t₂, dite_true, dite_false]
        rw [← hy₂ ⟨s, hs⟩ t₂, mul_one]
    · by_cases t₂ : s ∈ S₂
      · simp only [ext1, hs, t₁, t₂, dite_true, dite_false]
        rw [hy₁ ⟨s, hs⟩ t₁, one_mul]
      · simp only [ext1, hs, t₁, t₂, dite_true, dite_false]
        rw [hy₁ ⟨s, hs⟩ t₁, hy₂ ⟨s, hs⟩ t₂, sub_self, mul_zero, zpow_zero, one_mul]
  · have t₁ : s ∉ S₁ := fun h => hs (i₁ h)
    have t₂ : s ∉ S₂ := fun h => hs (i₂ h)
    simp only [ext1, hs, t₁, t₂, dite_false, mul_one]

theorem conv_aux {a b d : ℚˣ} (h : a = b * d) :
    ((a : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv =
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫
        (((b : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ⊗ₘ ((d : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)))) := by
  rw [h, Units.val_mul, tensorHom_def, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Category.id_comp, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Linear.comp_smul,
    Category.comp_id, smul_smul]

/-- The character `g ↦ ∏_{s ∈ S} lc(g_s)^{e_s}` of `G(K)^S` (a square root of `pairChar`). -/
def halfChar (S : Set ℚ) (hS : S.Finite) (e : S → ℤ) : (S → LoopGroup ℚ Hm ℚ) →* ℚˣ where
  toFun g := ∏ᶠ s, ext1 S (fun t => lc (g t) ^ e t) s
  map_one' := by
    refine (finprod_congr fun s => ?_).trans finprod_one
    by_cases h : s ∈ S <;> simp [ext1, h]
  map_mul' g g' := by
    rw [← finprod_mul_distrib (hS.subset (ext1_mulSupport _ _))
      (hS.subset (ext1_mulSupport _ _))]
    refine finprod_congr fun s => ?_
    by_cases h : s ∈ S <;> simp [ext1, h, mul_zpow]

theorem pairChar_eq_sq (S : Set ℚ) (hS : S.Finite) (e : S → ℤ) (g : S → LoopGroup ℚ Hm ℚ) :
    pairChar S hS e g = halfChar S hS e g ^ 2 := by
  change _ = (∏ᶠ s, ext1 S (fun t => lc (g t) ^ e t) s) ^ 2
  rw [finprod_pow (hS.subset (ext1_mulSupport _ _))]
  refine finprod_congr fun s => ?_
  by_cases h : s ∈ S <;> simp [ext1, h, two_mul, zpow_add, sq]

/-- One leg, `I = Fin 1`, at `x = 0`. -/
abbrev x0 : Fin 1 → ℚ := fun _ => 0

/-- One step. -/
abbrev p0 : Fin 1 → Fin 1 := fun _ => 0

/-- `Z_{∞x}`: the elements of `G(O)^S` that are central in `G(K)^S`. -/
abbrev centralArcGroup (S : Set ℚ) : Subgroup (S → ArcGroup ℚ Hm ℚ) :=
  (Subgroup.center (S → LoopGroup ℚ Hm ℚ)).comap ((ArcGroup.toLoopGroup ℚ Hm ℚ).compLeft S)

/-- `Z_{∞x}` at `x = 0`. -/
abbrev Zc : Type := centralArcGroup (Set.range x0)

/-- The square root `∏_s lc(z_s)^{ord y₀ - ord y₁}` of the action of `z` on `L0` at `c`. -/
def rootScalar (z : Zc) (c : ChainStack ℚ Hm x0 p0) : ℚˣ :=
  halfChar _ (Set.finite_range x0)
    (pairExp _ ((chainPair ℚ Hm x0 p0 subset_rfl 0 (Fin.last 1)).obj c).back)
    fun t => ArcGroup.toLoopGroup ℚ Hm ℚ (z.1 t)

theorem rootScalar_hom (z : Zc) {c c' : ChainStack ℚ Hm x0 p0} (f : c ⟶ c') :
    rootScalar z c = rootScalar z c' := by
  have h : pairExp (Set.range x0) ((chainPair ℚ Hm x0 p0 subset_rfl 0 (Fin.last 1)).obj c).back =
      pairExp (Set.range x0) ((chainPair ℚ Hm x0 p0 subset_rfl 0 (Fin.last 1)).obj c').back :=
    (pairExp_smul _ _ _).symm.trans
      (congrArg (pairExp _) ((chainPair ℚ Hm x0 p0 subset_rfl 0 (Fin.last 1)).map f).2)
  unfold rootScalar
  rw [h]

theorem rootScalar_mul (z w : Zc) (c : ChainStack ℚ Hm x0 p0) :
    rootScalar (z * w) c = rootScalar z c * rootScalar w c := by
  unfold rootScalar
  rw [← map_mul]
  congr 1
  funext t
  exact map_mul _ _ _

theorem rootScalar_one (c : ChainStack ℚ Hm x0 p0) : rootScalar 1 c = 1 := by
  unfold rootScalar
  rw [← map_one (halfChar (Set.range x0) (Set.finite_range x0) _)]
  exact congrArg _ (funext fun _ => map_one _)

/-- Multiplication by a unit. -/
def scalarIso (M : ModuleCat.{0} ℚ) (r : ℚˣ) : M ≅ M where
  hom := (r : ℚ) • 𝟙 M
  inv := ((r⁻¹ : ℚˣ) : ℚ) • 𝟙 M
  hom_inv_id := by
    rw [Linear.smul_comp, Category.id_comp, smul_smul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Category.id_comp, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]

theorem tensorPow2_smul (M : ModuleCat.{0} ℚ) (r : ℚ) :
    (tensorPowFunctor (ModuleCat.{0} ℚ) 2).map (r • 𝟙 M) = (r * r) • 𝟙 _ := by
  change (𝟙 _ ⊗ₘ (r • 𝟙 M)) ⊗ₘ (r • 𝟙 M) = _
  simp only [tensorHom_def, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Linear.comp_smul,
    Category.comp_id, smul_smul]
  rfl

theorem w_aux {A B : ModuleCat.{0} ℚ} (h : A ⟶ B) (s t : ℚ) (hst : s = t) :
    (s • 𝟙 A) ≫ h = h ≫ (t • 𝟙 B) := by
  rw [hst, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- The image of `z` in `G(K)^{x(I)}`. -/
abbrev centralLoop (z : Zc) : Set.range x0 → LoopGroup ℚ Hm ℚ :=
  fun t => ArcGroup.toLoopGroup ℚ Hm ℚ (z.1 t)

/-- An arc that is central in `G(K)` fixes every point of `Gr`. -/
theorem central_smul (a : ArcGroup ℚ Hm ℚ) (y : AffineGrassmannian ℚ Hm ℚ)
    (h : ∀ g : LoopGroup ℚ Hm ℚ,
      g * ArcGroup.toLoopGroup ℚ Hm ℚ a = ArcGroup.toLoopGroup ℚ Hm ℚ a * g) :
    ArcGroup.toLoopGroup ℚ Hm ℚ a • y = y := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  change (QuotientGroup.mk (ArcGroup.toLoopGroup ℚ Hm ℚ a * g) : AffineGrassmannian ℚ Hm ℚ) =
    QuotientGroup.mk g
  rw [← h g]
  exact QuotientGroup.eq.2 ⟨a⁻¹, by
    rw [map_inv, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]⟩

/-- The automorphism of `c` given by `z`. -/
def centralAut (z : Zc) (c : ChainStack ℚ Hm x0 p0) : c ⟶ c :=
  have h : centralLoop z • c.obj.back = c.obj.back :=
    funext fun t => funext fun j => central_smul (z.1 t) (c.obj.back t j) fun g =>
      congrFun (Subgroup.mem_center_iff.mp (Subgroup.mem_comap.mp z.2) fun _ => g) t
  ObjectProperty.homMk ⟨centralLoop z, h⟩

/-- `G(O)` is commutative for `𝔾_m`: `(f * g)(T) = (g * f)(T)` determines the point. -/
theorem toLoopGroup_injective : Function.Injective (ArcGroup.toLoopGroup ℚ Hm ℚ) := by
  intro a b h
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun z => ?_))
  have h' : HahnSeries.ofPowerSeries ℤ ℚ (a.val.ofConv z) =
      HahnSeries.ofPowerSeries ℤ ℚ (b.val.ofConv z) :=
    congrArg (fun u : LoopGroup ℚ Hm ℚ => u.val.ofConv z) h
  exact HahnSeries.ofPowerSeries_injective h'

/-- Elements of `Z_{∞x}` are central in `G(O)^S`. -/
theorem central_comm {S : Set ℚ} (z : centralArcGroup S) (a : S → ArcGroup ℚ Hm ℚ) :
    a * z.1 = z.1 * a := funext fun y => toLoopGroup_injective <| by
  have h := congrFun (Subgroup.mem_center_iff.mp (Subgroup.mem_comap.mp z.2)
    fun y => ArcGroup.toLoopGroup ℚ Hm ℚ (a y)) y
  simpa only [Pi.mul_apply, map_mul, MonoidHom.compLeft_apply, Function.comp_apply] using h

/-- Scalar endomorphisms compose by multiplying the scalars. -/
theorem scalar_comp_scalar {M : ModuleCat.{0} ℚ} {u v q : M ⟶ M} {a b d : ℚˣ}
    (hu : u = (a : ℚ) • 𝟙 M) (hv : v = (b : ℚ) • 𝟙 M) (hq : q = (d : ℚ) • 𝟙 M)
    (hd : d = b * a) : u ≫ v = q := by
  rw [hu, hv, hq, hd, Units.val_mul, Linear.smul_comp, Category.id_comp, smul_smul, mul_comm]

/-- Scalar endomorphisms commute with every map. -/
theorem comp_scalar {M N : ModuleCat.{0} ℚ} {u : N ⟶ N} {v : M ⟶ M} (q : M ⟶ N) {a b : ℚˣ}
    (hu : u = (b : ℚ) • 𝟙 N) (hv : v = (a : ℚ) • 𝟙 M) (h : a = b) : q ≫ u = v ≫ q := by
  rw [hu, hv, h, Linear.comp_smul, Category.comp_id, Linear.smul_comp, Category.id_comp]

open Limits

/-- Sheaves of `ℚ`-vector spaces on the discrete space `X` (families `(M_x)_x`). -/
abbrev Sh (X : Type) : Type 1 := Discrete (ULift.{1} X) ⥤ ModuleCat.{0} ℚ

/-- The map of index categories induced by `f : X → Y`. -/
def pullIdx {X Y : Type} (f : X → Y) : Discrete (ULift.{1} X) ⥤ Discrete (ULift.{1} Y) :=
  Discrete.functor fun x => ⟨⟨f x.down⟩⟩

/-- `f^*M = M ∘ f`. -/
abbrev shPull {X Y : Type} (f : X → Y) : Sh Y ⥤ Sh X :=
  (Functor.whiskeringLeft _ _ _).obj (pullIdx f)

/-- `(f_!M)_y = ⊕_{f x = y} M_x`. -/
def shPush {X Y : Type} (f : X → Y) : Sh X ⥤ Sh Y where
  obj M := Discrete.functor fun y => ∐ fun x : {x : X // f x = y.down} => M.obj ⟨⟨x.1⟩⟩
  map α := Discrete.natTrans fun y => Limits.Sigma.map fun x => α.app ⟨⟨x.1⟩⟩
  map_id M := by
    ext y : 2
    exact Sigma.hom_ext _ _ fun x => by simp
  map_comp α β := by
    ext y : 2
    exact Sigma.hom_ext _ _ fun x => by simp

/-- The identity shift (only the heart of `D(X)` is modelled). -/
def trivialShift (X : Type) : ShiftMkCore (Sh X) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := (Functor.leftUnitor _).symm
  assoc_hom_app _ _ _ _ := by simp
  zero_add_hom_app _ _ := by simp
  add_zero_hom_app _ _ := by simp

/-- `(𝟙_! M)_y = ⊕_{x = y} M_x ≅ M_y`. -/
def pushIdIso {X : Type} (M : Sh X) (y : X) :
    ∐ (fun x : {x : X // x = y} => M.obj ⟨⟨x.1⟩⟩) ≅ M.obj ⟨⟨y⟩⟩ where
  hom := Sigma.desc fun x => M.map (Discrete.eqToHom (ULift.ext _ _ x.2))
  inv := Sigma.ι (fun x : {x : X // x = y} => M.obj ⟨⟨x.1⟩⟩) ⟨y, rfl⟩
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun ⟨x, hx⟩ => ?_
    subst hx
    rw [Sigma.ι_desc_assoc, show Discrete.eqToHom _ = 𝟙 _ from Subsingleton.elim _ _, M.map_id,
      Category.id_comp, Category.comp_id]
  inv_hom_id := by
    rw [Sigma.ι_desc, show Discrete.eqToHom _ = 𝟙 _ from Subsingleton.elim _ _, M.map_id]

lemma pushIdIso_inv_naturality {X : Type} {M N : Sh X} (α : M ⟶ N) (y : X) :
    α.app ⟨⟨y⟩⟩ ≫ (pushIdIso N y).inv =
      (pushIdIso M y).inv ≫ ((shPush fun x : X => x).map α).app ⟨⟨y⟩⟩ := by
  simp only [pushIdIso, shPush, Discrete.natTrans_app]
  exact (Sigma.ι_map (fun x : {x : X // x = y} => α.app ⟨⟨x.1⟩⟩) ⟨y, rfl⟩).symm

/-- The sheaf formalism of sheaves of `ℚ`-vector spaces on discrete spaces: `f^*M = M ∘ f`,
`(f_!M)_y = ⊕_{f x = y} M_x`. -/
def shModel : ShriekSheafFormalism.{1} (Type) where
  D X := Sh X
  hasShift X := hasShiftMk _ _ (trivialShift X)
  pull f := shPull fun x => f x
  pushShriek f := shPush fun x => f x
  pullId X := NatIso.ofComponents (fun M => Discrete.natIso fun _ => Iso.refl _)
  pullComp f g := NatIso.ofComponents (fun M => Discrete.natIso fun _ => Iso.refl _)
  pushShriekId X := (NatIso.ofComponents
    (fun M => Discrete.natIso fun y => (pushIdIso M y.as.down).symm)
    (fun α => by
      ext y : 2
      exact pushIdIso_inv_naturality α y.as.down)).symm

/-- The constant sheaf `ℚ` on `Z` extended by zero. -/
def skyscraper {X : Type} (Z : Set X) : shModel.D X :=
  (Discrete.functor fun x => ModuleCat.of ℚ (PLift (x.down ∈ Z) → ℚ) : Sh X)

lemma shModel_comp_app {X : Type} {A B D : shModel.D X} (f : A ⟶ B) (g : B ⟶ D)
    (x : Discrete (ULift.{1} X)) :
    NatTrans.app (f ≫ g) x = NatTrans.app f x ≫ NatTrans.app g x := rfl

lemma shModel_eqToHom_app {X : Type} {A B : shModel.D X} (h : A = B)
    (x : Discrete (ULift.{1} X)) :
    NatTrans.app (eqToHom h) x = eqToHom (Functor.congr_obj h x) := by
  subst h
  rfl

/-- The space `Cht = ℤ/2 × {0, 1, 2}`, on which `Ξ = ℤ/2` acts freely on the first factor. -/
abbrev Cht : Type := ZMod 2 × Fin 3

/-- The quotient `q : Cht → Cht/Ξ = {0, 1, 2}`. -/
def qΞ : Cht ⟶ Fin 3 := TypeCat.ofHom Prod.snd

/-- The action `Ξ × Cht → Cht`, `(ξ, (a, b)) ↦ (ξ + a, b)`. -/
def actΞ : (ZMod 2 × Cht : Type) ⟶ Cht := TypeCat.ofHom fun a => (a.1 + a.2.1, a.2.2)

/-- The projection `Ξ × Cht → Cht`. -/
def prΞ : (ZMod 2 × Cht : Type) ⟶ Cht := TypeCat.ofHom Prod.snd

lemma actΞ_q : actΞ ≫ qΞ = prΞ ≫ qΞ := rfl

/-- The canonical `Ξ`-equivariant structure of `q^*S`. -/
def epsΞ (S : shModel.D (Fin 3)) :
    (shModel.pull actΞ).obj ((shModel.pull qΞ).obj S) ≅
      (shModel.pull prΞ).obj ((shModel.pull qΞ).obj S) :=
  Discrete.natIso fun _ => Iso.refl _

/-- The descent to `Cht/Ξ = {0, 1, 2}` of the pullback to `Cht = ℤ/2 × {0, 1, 2}` of the skyscraper
`ℚ` at `0`, with its canonical `Ξ = ℤ/2`-equivariant structure (the free translation action on the
first factor): `F` is the skyscraper itself, `q^*F ≅ q^*S` the identity.
Catalogue: nt-con-equivariant-descended-metaplectic-satake-sheaf-f-n-i-w-e. -/
def descendedSkyscraper : shModel.DescendedSheaf qΞ actΞ prΞ actΞ_q qΞ (skyscraper {0})
    (epsΞ (skyscraper {0})) where
  obj := skyscraper {0}
  iso := Iso.refl _
  compat := by
    refine NatTrans.ext (funext fun a => ?_)
    simp only [shModel_comp_app, shModel_eqToHom_app]
    simp [shModel, epsΞ, qΞ, actΞ, prΞ, pullIdx]
    rfl

/-- `G(ℚ) = ℚˣ`, the automorphisms of a `𝔾_m`-bundle on `ℙ¹_ℚ`. -/
abbrev Gq : Type := Points ℚ Hm ℚ

/-- Constant arcs `G(ℚ) → G(ℚ[[t]])`. -/
def constArc : Gq →* ArcGroup ℚ Hm ℚ := pointsMap ℚ Hm (Algebra.ofId ℚ (PowerSeries ℚ))

/-- `g ↦ g(T) ∈ ℚˣ`, through the constant arc. -/
def evT : Gq →* ℚˣ := lc.comp ((ArcGroup.toLoopGroup ℚ Hm ℚ).comp constArc)

/-- `T^m` is group-like: `(f * g)(T^m) = f(T^m) g(T^m)`. -/
theorem convMul_Tn {R : Type} [CommRing R] [Algebra ℚ R] (f g : WithConv (Hm →ₐ[ℚ] R)) (m : ℤ) :
    (f * g).ofConv (LaurentPolynomial.T m) =
      f.ofConv (LaurentPolynomial.T m) * g.ofConv (LaurentPolynomial.T m) := by
  have h : Coalgebra.comul (R := ℚ) (LaurentPolynomial.T m : Hm) =
      LaurentPolynomial.T m ⊗ₜ[ℚ] LaurentPolynomial.T m := LaurentPolynomial.comul_T m
  rw [AlgHom.convMul_apply, h, Algebra.TensorProduct.lift_tmul]

/-- Algebra maps out of `ℚ[T, T⁻¹]` agree if they agree on every `T^m`. -/
theorem hm_algHom_ext {R : Type} [CommRing R] [Algebra ℚ R] {φ ψ : Hm →ₐ[ℚ] R}
    (h : ∀ m : ℤ, φ (LaurentPolynomial.T m) = ψ (LaurentPolynomial.T m)) : φ = ψ :=
  AddMonoidAlgebra.algHom_ext h (AlgHom.ext fun r => by
    simp only [AlgHom.comp_apply]
    rw [show (AddMonoidAlgebra.singleZeroAlgHom r : Hm) = algebraMap ℚ Hm r from rfl,
      AlgHom.commutes, AlgHom.commutes])

/-- The points of `𝔾_m` commute. -/
theorem conv_comm {R : Type} [CommRing R] [Algebra ℚ R] (f g : WithConv (Hm →ₐ[ℚ] R)) :
    f * g = g * f := by
  refine WithConv.ofConv_injective (hm_algHom_ext fun m => ?_)
  rw [convMul_Tn, convMul_Tn, mul_comm]

theorem loop_comm (a b : LoopGroup ℚ Hm ℚ) : a * b = b * a := Units.ext (conv_comm _ _)

/-- `G(O)` acts trivially on `Gr` for the commutative group `𝔾_m`. -/
theorem smul_mk_arc (g : ArcGroup ℚ Hm ℚ) (a : LoopGroup ℚ Hm ℚ) :
    g • (QuotientGroup.mk a : AffineGrassmannian ℚ Hm ℚ) = QuotientGroup.mk a := by
  change (QuotientGroup.mk (ArcGroup.toLoopGroup ℚ Hm ℚ g * a) : AffineGrassmannian ℚ Hm ℚ) = _
  rw [loop_comm]
  exact QuotientGroup.mk_mul_of_mem a ⟨g, rfl⟩

/-- `T ↦ t^m`. -/
def tpowAlg (m : ℤ) : Hm →ₐ[ℚ] LaurentSeries ℚ :=
  AddMonoidAlgebra.lift ℚ (LaurentSeries ℚ) ℤ
    { toFun := fun n => HahnSeries.single (m * n.toAdd) 1
      map_one' := by simp only [toAdd_one, mul_zero, HahnSeries.single_zero_one]
      map_mul' := fun a b => by
        simp only [toAdd_mul, mul_add, HahnSeries.single_mul_single, mul_one] }

/-- The point `t^m ∈ G(K)`, the lattice `t^m O`. -/
def tpow (m : ℤ) : LoopGroup ℚ Hm ℚ := Points.ofAlgHom ℚ Hm (tpowAlg m)

theorem tpow_apply (m n : ℤ) : (tpow m).val.ofConv (LaurentPolynomial.T n) =
    HahnSeries.single (m * n) 1 := by
  change tpowAlg m (AddMonoidAlgebra.single n 1) = _
  rw [tpowAlg, AddMonoidAlgebra.lift_single]
  rw [Algebra.smul_def, map_one, one_mul]
  rfl

theorem tpow_add (a b : ℤ) : tpow (a + b) = tpow a * tpow b := by
  refine Units.ext (WithConv.ofConv_injective (hm_algHom_ext fun n => ?_))
  rw [Units.val_mul, convMul_Tn, tpow_apply, tpow_apply, tpow_apply,
    HahnSeries.single_mul_single, mul_one, add_mul]

theorem tpow_zero : tpow 0 = 1 := by
  have h := tpow_add 0 0
  rw [add_zero] at h
  exact (mul_eq_left.mp h.symm)

theorem lc_tpow (m : ℤ) : lc (tpow m) = 1 := by
  ext
  change (HahnSeries.leadingCoeff ((tpow m).val.ofConv Tc)) = 1
  rw [tpow_apply, HahnSeries.leadingCoeff_of_single]

theorem grOrd_tpow (m : ℤ) : grOrd (QuotientGroup.mk (tpow m)) = m := by
  change ((tpow m).val.ofConv Tc).order = m
  rw [tpow_apply, mul_one, HahnSeries.order_single one_ne_zero]

section Hecke

variable {I : Type} (x : I → ℚ) {n : ℕ} (p : I → Fin n)

/-- A `ℚ`-point of `Hecke_I^{(I₁,…,I_n)}(ℙ¹)` at `x` (`𝔾_m`, legs in `𝔸¹(ℚ) = ℚ`): `G_n = O(deg)`
and the modifications `G₀ ⇢ ⋯ ⇢ G_n` at `y ∈ x(I)`, by the orders `ords y j` of the lattices
`t^{ords y j} O` of `G_j` at `y` relative to `G_n`
(Beauville–Laszlo: `G_j = O(deg - ∑_y ords y j)`);
step `j` is trivial at `y` unless a leg of `I_j` is at `y`. -/
structure HkPt where
  /-- The degree of `G_n`. -/
  deg : ℤ
  /-- The lattice orders. -/
  ords : Set.range x → Fin (n + 1) → ℤ
  ords_last : ∀ y, ords y (Fin.last n) = 0
  ords_step : ∀ (y : Set.range x) (j : Fin n), (∀ i, p i = j → x i ≠ y.1) →
    ords y j.castSucc = ords y j.succ

/-- The automorphisms `G(ℚ)` of a point (acting on every `G_j`) fix its isomorphism class. -/
instance : MulAction Gq (HkPt x p) where
  smul _ h := h
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- `Hecke_I^{(I₁,…,I_n)}(ℙ¹)` at `x`, on `ℚ`-points: isomorphism classes with automorphism
group `G(ℚ)`. -/
abbrev Hk : Type := ActionCategory Gq (HkPt x p)

end Hecke

/-- A `ℚ`-point `O(deg)` of `Bun_{𝔾_m}(ℙ¹)`. -/
structure BunPt where
  /-- The degree. -/
  deg : ℤ

instance : MulAction Gq BunPt where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- `Bun_{𝔾_m}(ℙ¹_ℚ)` on `ℚ`-points: `O(d)`, `d ∈ ℤ`, with automorphisms `G(ℚ)`. -/
abbrev BunGm : Type := ActionCategory Gq BunPt

open Classical in
/-- An integer family on `S ⊆ ℚ` extended by `0`. -/
def extZ (S : Set ℚ) (f : S → ℤ) : ℚ → ℤ := fun s => if h : s ∈ S then f ⟨s, h⟩ else 0

theorem extZ_support (S : Set ℚ) (f : S → ℤ) : Function.support (extZ S f) ⊆ S :=
  fun s hs => by
    by_contra h
    exact hs (by simp [extZ, h])

/-- The isomorphism of points with equal image under a trivial action. -/
def trivIso {X : Type} [MulAction Gq X] (htriv : ∀ (g : Gq) (a : X), g • a = a)
    {a b : ActionCategory Gq X} (h : a.back = b.back) : a ≅ b where
  hom := ⟨(1 : Gq), by change (1 : Gq) • a.back = b.back; rw [htriv]; exact h⟩
  inv := ⟨(1 : Gq), by change (1 : Gq) • b.back = a.back; rw [htriv]; exact h.symm⟩
  hom_inv_id := by apply Subtype.ext; exact mul_one (1 : Gq)
  inv_hom_id := by apply Subtype.ext; exact mul_one (1 : Gq)

section HeckeMaps

variable {I : Type} [Fintype I] (x : I → ℚ) {n : ℕ} (p : I → Fin n)

/-- The degree `deg G_j = deg - ∑_y ords y j`. -/
def hkDeg (h : HkPt x p) (j : Fin (n + 1)) : ℤ :=
  h.deg - ∑ᶠ s, extZ (Set.range x) (fun y => h.ords y j) s

/-- `G_j : Hecke → Bun`. -/
def hkBun (j : Fin (n + 1)) : Hk x p ⥤ BunGm :=
  ActionCategory.functorOfEquivariant (MonoidHom.id Gq) (fun h => (⟨hkDeg x p h j⟩ : BunPt))
    fun _ _ => rfl

/-- Constants `G(ℚ) → G(O)^{x(I)}`. -/
def constPi (S : Set ℚ) : Gq →* (S → ArcGroup ℚ Hm ℚ) where
  toFun g _ := constArc g
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

/-- The chain `(t^{ords y j} O)_j` in `Gr` at each `y`. -/
def hkChain (h : HkPt x p) : Chains ℚ Hm x n := fun y j => QuotientGroup.mk (tpow (h.ords y j))

/-- Constants, as loops, fix the points `t^m O` of `Gr`. -/
theorem smul_mk_const (g : Gq) (m : ℤ) :
    ArcGroup.toLoopGroup ℚ Hm ℚ (constArc g) •
      (QuotientGroup.mk (tpow m) : AffineGrassmannian ℚ Hm ℚ) = QuotientGroup.mk (tpow m) := by
  have h : constArc g • (QuotientGroup.mk (tpow m) : AffineGrassmannian ℚ Hm ℚ) =
      QuotientGroup.mk (tpow m) := smul_mk_arc _ _
  exact h

/-- `Hecke → Gr_I^{(I₁,…,I_n)}/G_{∞x}`. -/
def hkToGr : Hk x p ⥤ ChainStack ℚ Hm x p :=
  ObjectProperty.lift _ (ActionCategory.functorOfEquivariant
    (((ArcGroup.toLoopGroup ℚ Hm ℚ).compLeft (Set.range x)).comp (constPi (Set.range x)))
    (hkChain x p) fun g h => funext fun y => funext fun j =>
      (smul_mk_const g (h.ords y j)).symm)
    fun h y j hj =>
      congrArg (fun m : ℤ => (QuotientGroup.mk (tpow m) : AffineGrassmannian ℚ Hm ℚ))
        (h.back.ords_step y j fun i hi hxi => hj ⟨i, hi, hxi⟩)

/-- The restriction of a point along a surjection `ζ : I → J`. -/
def hkRestrict {I J : Type} (ζ : I → J) (hζ : ζ.Surjective) (x : J → ℚ) {n : ℕ} (p : J → Fin n)
    (h : HkPt x p) : HkPt (x ∘ ζ) (p ∘ ζ) where
  deg := h.deg
  ords t := h.ords (Set.inclusion (Set.range_comp_subset_range ζ x) t)
  ords_last _ := h.ords_last _
  ords_step y j hj := h.ords_step _ j fun i hi hx => by
    obtain ⟨i', rfl⟩ := hζ i
    exact hj i' hi hx

/-- Fusion of Hecke stacks. -/
def hkFus {I J : Type} (ζ : I → J) (hζ : ζ.Surjective) (x : J → ℚ) {n : ℕ} (p : J → Fin n) :
    Hk x p ⥤ Hk (x ∘ ζ) (p ∘ ζ) :=
  ActionCategory.functorOfEquivariant (MonoidHom.id Gq) (hkRestrict ζ hζ x p) fun _ _ => rfl

omit [Fintype I] in
theorem stepIncl (j : Fin n) : (Set.range fun i : {i // p i = j} => x i) ⊆ Set.range x :=
  fun _ ⟨i, hi⟩ => ⟨i.1, hi⟩

/-- The step `G_j ⇢ G_{j+1}` as a point of `Hecke_{I_j}^{(I_j)}`: `G_1 = G_{j+1}`, the lattice
`t^{ords y j - ords y (j+1)} O` at `y`. -/
def hkStepPt (j : Fin n) (h : HkPt x p) :
    HkPt (fun i : {i // p i = j} => x i) (fun _ => (0 : Fin 1)) where
  deg := hkDeg x p h j.succ
  ords t := ![h.ords (Set.inclusion (stepIncl x p j) t) j.castSucc -
    h.ords (Set.inclusion (stepIncl x p j) t) j.succ, 0]
  ords_last _ := by simp
  ords_step y _ hj := by
    obtain ⟨i, hi⟩ := y.2
    exact (hj i (Subsingleton.elim _ _) hi).elim

/-- The step maps. -/
def hkStep (j : Fin n) : Hk x p ⥤ Hk (fun i : {i // p i = j} => x i) (fun _ => (0 : Fin 1)) :=
  ActionCategory.functorOfEquivariant (MonoidHom.id Gq) (hkStepPt x p j) fun _ _ => rfl

theorem finsum_extZ_restrict {S T : Set ℚ} (hST : T ⊆ S) (hTS : S ⊆ T) (f : S → ℤ) :
    ∑ᶠ s, extZ T (fun t => f (Set.inclusion hST t)) s = ∑ᶠ s, extZ S f s := by
  refine finsum_congr fun s => ?_
  by_cases h : s ∈ S
  · simp only [extZ, h, hTS h, dite_true]
  · have h' : s ∉ T := fun h' => h (hST h')
    simp only [extZ, h, h', dite_false]

theorem hkDeg_restrict {I J : Type} [Fintype I] [Fintype J] (ζ : I → J) (hζ : ζ.Surjective)
    (x : J → ℚ) {n : ℕ} (p : J → Fin n) (h : HkPt x p) (j : Fin (n + 1)) :
    hkDeg (x ∘ ζ) (p ∘ ζ) (hkRestrict ζ hζ x p h) j = hkDeg x p h j := by
  unfold hkDeg
  congr 1
  exact finsum_extZ_restrict (Set.range_comp_subset_range ζ x)
    (fun s ⟨j, hj⟩ => (hζ j).elim fun i hi => ⟨i, by simp [hi, hj]⟩) (fun y => h.ords y j)

theorem hkDeg_step_src (j : Fin n) (h : HkPt x p) :
    hkDeg _ _ (hkStepPt x p j h) 0 = hkDeg x p h j.castSucc := by
  have hfin : ∀ f : Set.range x → ℤ, (Function.support (extZ (Set.range x) f)).Finite :=
    fun f => (Set.finite_range x).subset (extZ_support _ _)
  have key : ∀ s, extZ (Set.range fun i : {i // p i = j} => x i)
      (fun y => (hkStepPt x p j h).ords y 0) s =
      extZ (Set.range x) (fun y => h.ords y j.castSucc) s -
        extZ (Set.range x) (fun y => h.ords y j.succ) s := by
    intro s
    by_cases hs : s ∈ Set.range x
    · by_cases ht : s ∈ Set.range fun i : {i // p i = j} => x i
      · simp only [extZ, hs, ht, dite_true]
        rfl
      · simp only [extZ, hs, ht, dite_true, dite_false]
        have h0 := h.ords_step ⟨s, hs⟩ j fun i hi hxi => ht ⟨⟨i, hi⟩, hxi⟩
        rw [h0, sub_self]
    · have ht : s ∉ Set.range fun i : {i // p i = j} => x i := fun h' => hs (stepIncl x p j h')
      simp only [extZ, hs, ht, dite_false, sub_zero]
  unfold hkDeg
  rw [finsum_congr key, finsum_sub_distrib (hfin _) (hfin _)]
  change hkDeg x p h j.succ - _ = _
  unfold hkDeg
  ring

theorem hkDeg_step_tgt (j : Fin n) (h : HkPt x p) :
    hkDeg _ _ (hkStepPt x p j h) (Fin.last 1) = hkDeg x p h j.succ := by
  have key : ∀ s, extZ (Set.range fun i : {i // p i = j} => x i)
      (fun y => (hkStepPt x p j h).ords y (Fin.last 1)) s = 0 := by
    intro s
    by_cases ht : s ∈ Set.range fun i : {i // p i = j} => x i
    · simp only [extZ, ht, dite_true]
      rfl
    · simp only [extZ, ht, dite_false]
  unfold hkDeg
  rw [finsum_congr key, finsum_zero, sub_zero]
  rfl

/-- The iso `t^{b} : (t^{a-b}, e) ≅ (t^a, t^b)` in `Gr_{I_j}^{(I_j)}/G_{∞x}` at each `y`. -/
def stepPairHom (j : Fin n) (h : Hk x p) :
    ((hkStep x p j ⋙ hkToGr _ _ ⋙ chainPair ℚ Hm (fun i : {i // p i = j} => x i) (fun _ => 0)
      subset_rfl 0 (Fin.last 1)).obj h) ⟶
    ((hkToGr x p ⋙ chainPair ℚ Hm x p (T := Set.range fun i : {i // p i = j} => x i)
      (stepIncl x p j) j.castSucc j.succ).obj h) :=
  ⟨fun t => tpow (h.back.ords (Set.inclusion (stepIncl x p j) t) j.succ), by
    funext t
    refine Prod.ext ?_ ?_
    · change (QuotientGroup.mk (tpow _ * tpow (h.back.ords _ j.castSucc - h.back.ords _ j.succ)) :
        AffineGrassmannian ℚ Hm ℚ) = QuotientGroup.mk (tpow _)
      rw [← tpow_add, add_sub_cancel]
    · change (QuotientGroup.mk (tpow _ * tpow 0) : AffineGrassmannian ℚ Hm ℚ) =
        QuotientGroup.mk (tpow _)
      rw [tpow_zero, mul_one]⟩

end HeckeMaps

theorem hkPt_triv {I : Type} (x : I → ℚ) {n : ℕ} (p : I → Fin n) (g : Gq) (a : HkPt x p) :
    g • a = a := rfl

theorem bunPt_triv (g : Gq) (a : BunPt) : g • a = a := rfl

/-- The expansion at `a` of a function on `𝔸¹`, in the coordinate `t = T - a`. -/
def expandAt (a : ℚ) : Polynomial ℚ →ₐ[ℚ] LaurentSeries ℚ :=
  Polynomial.aeval (HahnSeries.single 1 1 + HahnSeries.C a)

/-- The compatibilities of the maps `hkBun`, `hkToGr`, `hkFus`, `hkStep` between the Hecke stacks
`Hk x p` of `𝔾_m` on `ℙ¹_ℚ`. -/
structure HeckeIsos where
  /-- Fusion does not change `G_j`. -/
  fus_bun {I J : Type} [Fintype I] [Fintype J] (ζ : I → J) (hζ : ζ.Surjective) (x : J → ℚ)
    {n : ℕ} (p : J → Fin n) (j : Fin (n + 1)) :
    hkFus ζ hζ x p ⋙ hkBun (x ∘ ζ) (p ∘ ζ) j ≅ hkBun x p j
  /-- Fusion does not change the lattices at the legs. -/
  fus_toGr {I J : Type} [Fintype I] [Fintype J] (ζ : I → J) (hζ : ζ.Surjective) (x : J → ℚ)
    {n : ℕ} (p : J → Fin n) (a b : Fin (n + 1)) :
    hkFus ζ hζ x p ⋙ hkToGr (x ∘ ζ) (p ∘ ζ) ⋙ chainPair ℚ Hm (x ∘ ζ) (p ∘ ζ) subset_rfl a b ≅
      hkToGr x p ⋙ chainPair ℚ Hm x p (T := Set.range (x ∘ ζ))
        (fun _ ⟨i, hi⟩ => ⟨ζ i, hi⟩) a b
  /-- Step `j` starts at `G_j`. -/
  step_src {I : Type} [Fintype I] (x : I → ℚ) {n : ℕ} (p : I → Fin n) (j : Fin n) :
    hkStep x p j ⋙ hkBun (fun i : {i // p i = j} => x i) (fun _ => (0 : Fin 1)) 0 ≅
      hkBun x p j.castSucc
  /-- Step `j` ends at `G_{j+1}`. -/
  step_tgt {I : Type} [Fintype I] (x : I → ℚ) {n : ℕ} (p : I → Fin n) (j : Fin n) :
    hkStep x p j ⋙ hkBun (fun i : {i // p i = j} => x i) (fun _ => (0 : Fin 1)) (Fin.last 1) ≅
      hkBun x p j.succ
  /-- The lattice of step `j` is the pair of the lattices `j` and `j + 1`. -/
  step_toGr {I : Type} [Fintype I] (x : I → ℚ) {n : ℕ} (p : I → Fin n) (j : Fin n) :
    hkStep x p j ⋙ hkToGr _ _ ⋙ chainPair ℚ Hm (fun i : {i // p i = j} => x i) (fun _ => 0)
      subset_rfl 0 (Fin.last 1) ≅
    hkToGr x p ⋙ chainPair ℚ Hm x p (T := Set.range fun i : {i // p i = j} => x i)
      (stepIncl x p j) j.castSucc j.succ

/-- The Hecke stacks of `𝔾_m` on `ℙ¹_ℚ`, legs in `𝔸¹(ℚ) = ℚ`, on `ℚ`-points: a point is
`G_n = O(d)` with the modifications `G₀ ⇢ ⋯ ⇢ G_n` at `x(I)` given by lattice orders, automorphisms
`G(ℚ) = ℚˣ`; `G_j = O(d - ∑_y ords y j)`; the map to `Gr_I^{(I₁,…,I_n)}/G_{∞x}` is the chain of
lattices `t^{ords y j} O` (`G(ℚ)` acting by constants); fusion restricts the legs; step `j` is
`G_j ⇢ G_{j+1}` with lattice `t^{ords y j - ords y (j+1)} O`.
Catalogue: nt-def-metaplectic-datum-a-b. -/
def gmHecke : HeckeIsos where
  fus_bun ζ hζ x _ p j := NatIso.ofComponents
    (fun h => trivIso bunPt_triv (congrArg BunPt.mk (hkDeg_restrict ζ hζ x p h.back j)))
    fun f => by
      apply Subtype.ext
      change (1 : Gq) * _ = _ * (1 : Gq)
      rw [one_mul, mul_one]
      rfl
  fus_toGr ζ hζ x _ p a b := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  step_src x _ p j := NatIso.ofComponents
    (fun h => trivIso bunPt_triv (congrArg BunPt.mk (hkDeg_step_src x p j h.back)))
    fun f => by
      apply Subtype.ext
      change (1 : Gq) * _ = _ * (1 : Gq)
      rw [one_mul, mul_one]
      rfl
  step_tgt x _ p j := NatIso.ofComponents
    (fun h => trivIso bunPt_triv (congrArg BunPt.mk (hkDeg_step_tgt x p j h.back)))
    fun f => by
      apply Subtype.ext
      change (1 : Gq) * _ = _ * (1 : Gq)
      rw [one_mul, mul_one]
      rfl
  step_toGr x _ p j := NatIso.ofComponents
    (fun h => (Groupoid.isoEquivHom _ _).symm (stepPairHom x p j h)) fun {h h'} f => by
    obtain ⟨g, hg⟩ := f
    have hb : h.back = h'.back := hg
    apply Subtype.ext
    funext t
    change tpow (h'.back.ords _ _) * _ = _ * tpow (h.back.ords _ _)
    rw [← hb]
    exact loop_comm _ _

theorem scalar_nat (a b c : ℚ) (h : a = b * c) :
    (a • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ≫ (λ_ (𝟙_ _)).inv =
      (λ_ _).inv ≫ ((b • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ⊗ₘ (c • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)))) := by
  have := step_aux (𝟙 _) (𝟙 _) (c • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) b c (by rw [Category.id_comp])
  rw [Linear.smul_comp, Category.id_comp, h]
  simpa using this.symm

theorem prod_zpow_sum (a : ℚˣ) (F : Finset ℚ) (f : ℚ → ℤ) :
    ∏ s ∈ F, a ^ f s = a ^ ∑ s ∈ F, f s := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert s F hs ih => rw [Finset.prod_insert hs, Finset.sum_insert hs, ih, zpow_add]

/-- On constant loops `pairChar` is a power of the constant. -/
theorem pairChar_const (S : Set ℚ) (hS : S.Finite) (e : S → ℤ) (g : S → LoopGroup ℚ Hm ℚ)
    (a : ℚˣ) (hg : ∀ t, lc (g t) = a) :
    pairChar S hS e g = a ^ (2 * ∑ᶠ s, extZ S e s) := by
  have key : ∀ s, ext1 S (fun t => lc (g t) ^ (2 * e t)) s = a ^ (2 * extZ S e s) := by
    intro s
    by_cases h : s ∈ S <;> simp [ext1, extZ, h, hg]
  rw [pairChar_apply, finprod_congr key,
    finprod_eq_prod_of_mulSupport_subset _ (s := hS.toFinset) ?_,
    finsum_eq_sum_of_support_subset _ (s := hS.toFinset) ?_, Finset.mul_sum, prod_zpow_sum]
  · intro s hs
    rw [Set.Finite.coe_toFinset]
    exact extZ_support S e hs
  · intro s hs
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact hs (by simp [extZ, h])

theorem pairChar_lc_one (S : Set ℚ) (hS : S.Finite) (e : S → ℤ) (g : S → LoopGroup ℚ Hm ℚ)
    (hg : ∀ t, lc (g t) = 1) : pairChar S hS e g = 1 := by
  refine (finprod_congr fun s => ?_).trans finprod_one
  by_cases h : s ∈ S <;> simp [ext1, h, hg]

section Datum

variable {I : Type} [Fintype I] (x : I → ℚ) {n : ℕ} (p : I → Fin n)

theorem finsum_pairExp (h : Hk x p) :
    ∑ᶠ s, extZ (Set.range x) (pairExp _ ((chainPair ℚ Hm x p subset_rfl 0 (Fin.last n)).obj
      ((hkToGr x p).obj h)).back) s =
    ∑ᶠ s, extZ (Set.range x) (fun y => h.back.ords y 0) s -
      ∑ᶠ s, extZ (Set.range x) (fun y => h.back.ords y (Fin.last n)) s := by
  have hfin : ∀ f : Set.range x → ℤ, (Function.support (extZ (Set.range x) f)).Finite :=
    fun f => (Set.finite_range x).subset (extZ_support _ _)
  rw [← finsum_sub_distrib (hfin _) (hfin _)]
  refine finsum_congr fun s => ?_
  by_cases hs : s ∈ Set.range x
  · simp only [extZ, hs, dite_true]
    change grOrd (QuotientGroup.mk (tpow _)) - grOrd (QuotientGroup.mk (tpow _)) = _
    rw [grOrd_tpow, grOrd_tpow]
  · simp only [extZ, hs, dite_false, sub_zero]

end Datum

/-- `𝟙^{⊗(k+1)}`, bracketed to the right. -/
def PN : ℕ → ModuleCat.{0} ℚ
  | 0 => 𝟙_ _
  | k + 1 => 𝟙_ _ ⊗ PN k

/-- The canonical `𝟙 ≅ 𝟙 ⊗ (𝟙 ⊗ ⋯)`. -/
def canonN : ∀ k, 𝟙_ (ModuleCat.{0} ℚ) ≅ PN k
  | 0 => Iso.refl _
  | k + 1 => canonN k ≪≫ (λ_ _).symm

theorem objFoldr {ι : Type} : ∀ l : List ι,
    l.foldr (fun _ X => 𝟙_ (ModuleCat.{0} ℚ) ⊗ X) (𝟙_ _) = PN l.length
  | [] => rfl
  | _ :: l => congrArg (𝟙_ _ ⊗ ·) (objFoldr l)

theorem lam_eqToHom {X Y : ModuleCat.{0} ℚ} (h : X = Y) :
    (λ_ X).inv ≫ eqToHom (congrArg (𝟙_ _ ⊗ ·) h) = eqToHom h ≫ (λ_ Y).inv := by
  subst h
  simp

theorem wl_eqToHom {X Y : ModuleCat.{0} ℚ} (h : X = Y) :
    𝟙_ _ ◁ eqToHom h = eqToHom (congrArg (𝟙_ _ ⊗ ·) h) := by
  subst h
  simp

theorem canonN_cast {k k' : ℕ} (h : k = k') {Y : ModuleCat.{0} ℚ} (H : PN k = Y) (H' : PN k' = Y) :
    (canonN k).hom ≫ eqToHom H = (canonN k').hom ≫ eqToHom H' := by
  subst h
  rfl

theorem unitFoldr_eq {n : ℕ} : ∀ l : List (Fin n),
    (unitFoldr l).hom = (canonN l.length).hom ≫ eqToHom (objFoldr l).symm
  | [] => by
    simp only [unitFoldr, canonN, Iso.refl_hom, Category.id_comp]
    rfl
  | j :: l => by
    change (unitFoldr l).hom ≫ (λ_ _).inv = ((canonN l.length).hom ≫ (λ_ _).inv) ≫ eqToHom _
    rw [unitFoldr_eq l, Category.assoc, Category.assoc, lam_eqToHom (objFoldr l).symm]

/-- `(⊗_{j ∈ l} b_j) ⊗ Y ≅ b_{j₁} ⊗ (⋯ ⊗ (b_{j_m} ⊗ Y))`. -/
def foldrTensorRight {ι D : Type*} [Category D]
    [MonoidalCategory D] (b : ι → D) (Y : D) : ∀ l : List ι,
    l.foldr (fun j X => b j ⊗ X) (𝟙_ D) ⊗ Y ≅ l.foldr (fun j X => b j ⊗ X) Y
  | [] => λ_ Y
  | _ :: l => α_ _ _ _ ≪≫ tensorIso (Iso.refl _) (foldrTensorRight b Y l)

theorem ftr_unit {n : ℕ} : ∀ l : List (Fin n),
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫ ((unitFoldr l).hom ▷ 𝟙_ _) ≫
      (foldrTensorRight (fun _ => 𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _) l).hom = (unitFoldr l).hom
  | [] => by simp [unitFoldr, foldrTensorRight]
  | j :: l => by
    have key : (λ_ _).inv ▷ 𝟙_ (ModuleCat.{0} ℚ) ≫ (α_ _ _ _).hom ≫
        𝟙_ _ ◁ (foldrTensorRight (fun _ => 𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _) l).hom =
        (foldrTensorRight (fun _ => 𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _) l).hom ≫ (λ_ _).inv := by
      rw [← Category.assoc, ← leftUnitor_tensor_inv, leftUnitor_inv_naturality]
    change (λ_ _).inv ≫ (((unitFoldr l).hom ≫ (λ_ _).inv) ▷ 𝟙_ _) ≫ ((α_ _ _ _).hom ≫
      (𝟙 (𝟙_ _) ⊗ₘ (foldrTensorRight (fun _ => 𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _) l).hom)) =
        (unitFoldr l).hom ≫ (λ_ _).inv
    rw [id_tensorHom, comp_whiskerRight, Category.assoc, key, reassoc_of% (ftr_unit l)]

/-- The telescope `a₀ ≅ b₀ ⊗ a₁ ≅ b₀ ⊗ (b₁ ⊗ a₂) ≅ ⋯ ≅ b₀ ⊗ (⋯ ⊗ (b_{n-1} ⊗ a_n))` of
isomorphisms `a_j ≅ b_j ⊗ a_{j+1}`. -/
def telescope {D : Type*} [Category D] [MonoidalCategory D] :
    ∀ {n : ℕ} (a : Fin (n + 1) → D) (b : Fin n → D), (∀ j : Fin n, a j.castSucc ≅ b j ⊗ a j.succ) →
      (a 0 ≅ (List.finRange n).foldr (fun j X => b j ⊗ X) (a (Fin.last n)))
  | 0, _, _, _ => eqToIso (by
      simp only [Fin.isValue, Fin.last_zero, List.finRange_zero, List.foldr_nil])
  | _ + 1, a, b, e => eqToIso (by simp only [Fin.castSucc_zero]) ≪≫ e 0 ≪≫
      tensorIso (Iso.refl _) (telescope (a ∘ Fin.succ) (b ∘ Fin.succ) fun j => e j.succ) ≪≫
      eqToIso (by
        simp only [Function.comp_apply, Fin.succ_last, Nat.succ_eq_add_one, List.finRange_succ,
          List.foldr_cons, List.foldr_map])

theorem telescope_unit : ∀ {n : ℕ} (e : ∀ _ : Fin n, 𝟙_ (ModuleCat.{0} ℚ) ≅ 𝟙_ _ ⊗ 𝟙_ _),
    (∀ j, (e j).hom = (λ_ _).inv) →
    (telescope (fun _ : Fin (n + 1) => 𝟙_ (ModuleCat.{0} ℚ)) (fun _ => 𝟙_ _) e).hom =
      (canonN n).hom ≫ eqToHom (((objFoldr (List.finRange n)).trans
        (congrArg PN (List.length_finRange))).symm)
  | 0, _, _ => by
    simp only [telescope, eqToIso.hom, canonN, Iso.refl_hom]
    exact (Category.id_comp _).symm
  | n + 1, e, he => by
    have ih : (telescope ((fun _ : Fin (n + 2) => 𝟙_ (ModuleCat.{0} ℚ)) ∘ Fin.succ)
        ((fun _ : Fin (n + 1) => 𝟙_ (ModuleCat.{0} ℚ)) ∘ Fin.succ) fun j => e j.succ).hom = _ :=
      telescope_unit (fun j => e j.succ) fun j => he j.succ
    simp only [telescope, Iso.trans_hom, eqToIso.hom, tensorIso_hom, Iso.refl_hom, he 0]
    rw [ih, id_tensorHom, MonoidalCategory.whiskerLeft_comp, wl_eqToHom]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_id, Category.id_comp, eqToHom_refl]
    rw [← leftUnitor_inv_naturality_assoc]
    simp only [eqToHom_trans]
    show _ = ((canonN n).hom ≫ (λ_ (PN n)).inv) ≫ eqToHom _
    rw [Category.assoc]

end NT.Witnesses.AlgebraicGeometry.AffineGrassmannian.Metaplectic
