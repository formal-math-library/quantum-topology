import Canon.Lemmas.MainEquivalence.HighestParts.DegreeAutomorphisms
import Canon.Lemmas.MainEquivalence.HighestParts.SummedTensorators

/-!
# One automorphism for products that depend on a degree

Let products of representations depend on the points of a set, which the degrees of representations
permute.  For each base point they are products that depend on a degree.  If these are the ordinary
ones up to automorphisms and scalars, so are all of them, with one automorphism at each point: that
for the base point to which a representation takes the point.  The scalars can be chosen such that
none occurs if the first factor is a given one of infinite degree.

## Main results

* `MainEquivalence.exists_automorphism_of_degrees`: automorphisms given in each degree.
* `MainEquivalence.exists_pointAutomorphisms`: the automorphisms at the points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory FDComod
open MainEquivalence.CentralDegree

namespace MainEquivalence

/-- Scalars with given ratios. -/
private theorem exists_scalars {Γ M : Type*} [AddCommGroup Γ] [CommGroup M] {l : Γ}
    (hl : ∀ n : ℤ, n • l = 0 → n = 0) (f : Γ → M) (a : M) :
    ∃ s : Γ → M, s l = a ∧ ∀ x, s (l + x) = f x * s x := by
  obtain ⟨r, n, hn, hr⟩ := exists_section_zmultiples hl
  let T : Equiv.Perm (M × Γ) :=
    { toFun p := (f p.2 * p.1, l + p.2)
      invFun p := ((f (-l + p.2))⁻¹ * p.1, -l + p.2)
      left_inv p := by simp
      right_inv p := by simp }
  have hT (m : ℤ) (p : M × Γ) : ((T ^ m) p).2 = p.2 + m • l := by
    induction m using Int.induction_on generalizing p with
    | zero => simp
    | succ m h =>
      rw [zpow_add_one, Equiv.Perm.mul_apply, h, add_smul, one_smul]
      exact (add_assoc _ _ _).trans ((add_comm _ _).trans (add_assoc _ _ _))
    | pred m h =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply, h, sub_smul, one_smul, sub_eq_add_neg]
      exact (add_assoc _ _ _).trans ((add_comm _ _).trans (add_assoc _ _ _))
  let s (x : Γ) : M := ((T ^ n x) (1, r x)).1
  have hs (x : Γ) : s (l + x) = f x * s x := by
    have h := hr x 1
    rw [one_smul, add_comm] at h
    have h₁ : (T ^ n x) (1, r x) = (s x, x) := Prod.ext rfl ((hT _ _).trans (hn x))
    change ((T ^ n (l + x)) (1, r (l + x))).1 = _
    rw [h.1, h.2, add_comm, zpow_one_add, Equiv.Perm.mul_apply, h₁]
    rfl
  exact ⟨fun x => a * (s l)⁻¹ * s x, by simp, fun x => by simp only [hs]; ac_rfl⟩

variable {k S : Type u} {Γ : Type*} [Field k] [CommRing S] [Bialgebra k S] [AddCommGroup Γ]
  {ψ : S →ₐc[k] AddMonoidAlgebra k Γ}

/-- **An automorphism of representations** that is given on those of each degree. -/
theorem exists_automorphism_of_degrees [TensorCat.IsSemisimple (FDComod.{u, u} k S)]
    (hψ : ∀ (V : FDComod.{u, u} k S) [Simple V], ∃ γ, weightSpace ψ V γ = ⊤)
    (n : Γ → (𝟭 (FDComod.{u, u} k S) ≅ 𝟭 _)) (s : Γ → kˣ) :
    ∃ A : 𝟭 (FDComod.{u, u} k S) ≅ 𝟭 _, ∀ γ V, weightSpace ψ V γ = ⊤ →
      A.hom.app V = (s γ : k) • (n γ).hom.app V := by
  let P := Σ γ, {V : FDComod.{u, u} k S // weightSpace ψ V γ = ⊤}
  let a (p : P) : p.2.1 ≅ p.2.1 :=
    ⟨(s p.1 : k) • (n p.1).hom.app p.2.1, (↑(s p.1)⁻¹ : k) • (n p.1).inv.app p.2.1,
      by simp [smul_smul], by simp [smul_smul]⟩
  obtain ⟨A, hA⟩ := Functor.exists_iso_of_sums (P := P) (e := fun p => p.2.1)
    (F := 𝟭 (FDComod.{u, u} k S)) (G := 𝟭 _) (fun V => by
      obtain ⟨m, T, i, p, hT, h⟩ := SatakeTheory.exists_simple_sum V
      choose γ hγ using fun j => hψ (T j)
      exact ⟨m, fun j => ⟨γ j, T j, hγ j⟩, i, p, h⟩) a fun {p q} f => by
      change f ≫ (a q).hom = (a p).hom ≫ f
      by_cases hf : f = 0
      · rw [hf, Limits.zero_comp, Limits.comp_zero]
      · have h₁ : f ≫ (n q.1).hom.app q.2.1 = (n q.1).hom.app p.2.1 ≫ f := (n q.1).hom.naturality f
        change f ≫ ((s q.1 : k) • (n q.1).hom.app q.2.1) = ((s p.1 : k) • (n p.1).hom.app p.2.1) ≫ f
        rw [Linear.comp_smul, Linear.smul_comp, h₁]
        exact (congrArg (fun γ => (s γ : k) • (n γ).hom.app p.2.1 ≫ f)
          (weight_eq_of_hom_ne_zero p.2.2 q.2.2 hf)).symm
  exact ⟨A, fun γ V hV => hA ⟨γ, V, hV⟩⟩

/-- Natural automorphisms are scalars on irreducible representations. -/
theorem exists_app_eq_smul [IsAlgClosed k] (a : 𝟭 (FDComod.{u, u} k S) ≅ 𝟭 _)
    (V : FDComod.{u, u} k S) [Simple V] : ∃ r : kˣ, a.hom.app V = (r : k) • 𝟙 V := by
  have (M N : FDComod.{u, u} k S) : Module.Finite k (M ⟶ N) :=
    inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
  obtain ⟨r, hr⟩ := endomorphism_simple_eq_smul_id k (X := V) (a.hom.app V)
  refine ⟨.mk0 r fun h => id_nonzero V ?_, hr.symm⟩
  have h₁ := a.hom_inv_id_app V
  rw [← hr, h] at h₁
  simpa using h₁.symm

/-- The inverse automorphisms. -/
private theorem inv_tensor_comp {V W : FDComod.{u, u} k S} {e : V ⊗ W ⟶ V ⊗ W} {r : k}
    {a a' b : 𝟭 (FDComod.{u, u} k S) ≅ 𝟭 _}
    (h : e ≫ b.hom.app (V ⊗ W) = r • (a.hom.app V ⊗ₘ a'.hom.app W)) :
    (a.inv.app V ⊗ₘ a'.inv.app W) ≫ e = r • b.inv.app (V ⊗ W) := by
  have h₁ := congr((a.inv.app V ⊗ₘ a'.inv.app W) ≫ $h ≫ b.inv.app (V ⊗ W))
  rw [Category.assoc, Iso.hom_inv_id_app] at h₁
  refine Eq.trans ?_ (h₁.trans ?_)
  · exact congrArg (_ ≫ ·) (Category.comp_id e).symm
  · rw [Linear.smul_comp, Linear.comp_smul, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_app,
      Iso.inv_hom_id_app]
    exact congrArg (r • ·) ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _))

/-- Products of multiples. -/
private theorem exists_eq_smul {V V' W W' Z : FDComod.{u, u} k S} {f f' : V ⟶ V'}
    {g g' : W ⟶ W'} (hf : ∃ r : kˣ, f = (r : k) • f') (hg : ∃ r : kˣ, g = (r : k) • g')
    {e : V' ⊗ W' ⟶ Z} {h h' : V ⊗ W ⟶ Z} (he : ∃ r : kˣ, (f ⊗ₘ g) ≫ e = (r : k) • h)
    (he' : ∃ r : kˣ, (f' ⊗ₘ g') ≫ e = (r : k) • h') : ∃ r : kˣ, h = (r : k) • h' := by
  obtain ⟨r, rfl⟩ := hf
  obtain ⟨s, rfl⟩ := hg
  obtain ⟨t, ht⟩ := he
  obtain ⟨t', ht'⟩ := he'
  refine ⟨t⁻¹ * (r * s) * t', ?_⟩
  have h₁ : (((r : k) • f') ⊗ₘ ((s : k) • g')) = ((r * s : k)) • (f' ⊗ₘ g') := by
    simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm]
  rw [h₁, Linear.smul_comp, ht'] at ht
  have h₂ := congr((↑t⁻¹ : k) • $ht)
  rw [smul_smul, smul_smul, smul_smul, Units.inv_mul, one_smul] at h₂
  rw [← h₂]
  simp [mul_assoc]

variable [IsAlgClosed k] [TensorCat.IsSemisimple (FDComod.{u, u} k S)]
  (hψ : ∀ (V : FDComod.{u, u} k S) [Simple V], ∃ γ, weightSpace ψ V γ = ⊤) {B : Type*}
  {φ : Γ → Equiv.Perm B} (hφ : ∀ γ γ', φ (γ + γ') = φ γ * φ γ')
  {c : B → ∀ V W : FDComod.{u, u} k S, V ⊗ W ⟶ V ⊗ W}
  {E : B → ShiftedProducts fun γ (V : FDComod.{u, u} k S) => weightSpace ψ V γ = ⊤}
  (hE : ∀ b γ V W, ((E b).iso γ V W).hom = c (φ γ b) V W)
  {κ : B → Γ → (𝟭 (FDComod.{u, u} k S) ≅ 𝟭 _)} {P : B → ObjectProperty (FDComod.{u, u} k S)}
  (hP : ∀ b V [Simple V], P b V) (hP' : ∀ b V W [Simple W], P b V → P b (V ⊗ W))
  (h₁ : ∀ b V, P b V → ∃ y, weightSpace ψ V y = ⊤ ∧ ∀ γ (W : FDComod.{u, u} k S) [Simple W],
    ∃ r : k, r ≠ 0 ∧ ((E b).iso γ V W).hom ≫ (κ b γ).hom.app (V ⊗ W) =
      r • ((κ b γ).hom.app V ⊗ₘ (κ b (γ + y)).hom.app W))
  {C : FDComod.{u, u} k S} [Simple C] {l : Γ} (hC : weightSpace ψ C l = ⊤)
  (hl : ∀ n : ℤ, n • l = 0 → n = 0)
  (h₂ : ∀ b γ w, ∃ r : k, r ≠ 0 ∧ ∀ {W}, weightSpace ψ W w = ⊤ →
    ((E b).iso γ C W).hom ≫ (κ b γ).hom.app (C ⊗ W) =
      r • ((κ b γ).hom.app C ⊗ₘ (κ b (γ + l)).hom.app W))

include hψ hφ hE hP hP' h₁ hC hl h₂

/-- **One automorphism at each point** for products that depend on degrees. -/
theorem exists_pointAutomorphisms : ∃ A : B → (𝟭 (FDComod.{u, u} k S) ≅ 𝟭 _),
    (∀ b W, ((A b).hom.app C ⊗ₘ (A (φ l b)).hom.app W) ≫ c b C W = (A b).hom.app (C ⊗ W)) ∧
    ∃ P' : ObjectProperty (FDComod.{u, u} k S), (∀ V [Simple V], P' V) ∧
      ∀ V W [Simple W], P' V → P' (V ⊗ W) ∧ ∃ y, weightSpace ψ V y = ⊤ ∧ ∀ b, ∃ r : kˣ,
        ((A b).hom.app V ⊗ₘ (A (φ y b)).hom.app W) ≫ c b V W =
          (r : k) • (A b).hom.app (V ⊗ W) := by
  have hφ₁ (γ γ' : Γ) (b : B) : φ γ' (φ γ b) = φ (γ' + γ) b := congr($(hφ γ' γ) b).symm
  have hφ₀ (b : B) : φ 0 b = b := (φ 0).injective ((hφ₁ 0 0 b).trans (by rw [add_zero]))
  have hc (b : B) (γ : Γ) (V W : FDComod.{u, u} k S) :
      c b V W = ((E (φ γ b)).iso (-γ) V W).hom := by
    rw [hE, hφ₁, neg_add_cancel, hφ₀]
  -- the base point is the one to which the representation takes the point
  choose q hq using fun x γ => exists_app_eq_smul (κ x γ) C
  choose ρ hρ₀ hρ using h₂
  choose t ht ht' using fun x => exists_scalars hl
    (fun w => .mk0 _ (hρ₀ x (-(l + w)) w) * q x (-(l + w))) (q x (-l))
  choose A hA using fun b => exists_automorphism_of_degrees hψ
    (fun v => (κ (φ v b) (-v)).symm) fun v => t (φ v b) v
  have hq' (x : B) (γ : Γ) : (κ x γ).inv.app C = (↑(q x γ)⁻¹ : k) • 𝟙 C := by
    have h := (κ x γ).hom_inv_id_app C
    rw [hq, Linear.smul_comp] at h
    have h' := congr((↑(q x γ)⁻¹ : k) • $h)
    rw [smul_smul, Units.inv_mul, one_smul] at h'
    exact (Category.id_comp _).symm.trans h'
  have hA₁ (b : B) : (A b).hom.app C = 𝟙 C := by
    refine (hA b l C hC).trans ((congrArg (_ • ·) (hq' _ _)).trans ?_)
    rw [ht, smul_smul, Units.mul_inv, one_smul]
  have key (b : B) {w : Γ} {W : FDComod.{u, u} k S} (hW : weightSpace ψ W w = ⊤) :
      C ◁ (A (φ l b)).hom.app W ≫ c b C W = (A b).hom.app (C ⊗ W) := by
    have h := inv_tensor_comp (hρ (φ (l + w) b) (-(l + w)) w hW)
    rw [hA b (l + w) _ (weightSpace_tensorObj_eq_top hC hW), ht', hA (φ l b) w W hW, hφ₁,
      hc b (l + w), add_comm w l]
    have h' : -(l + w) + l = -w := by abel
    rw [h', hq'] at h
    set x := φ (l + w) b
    set γ := -(l + w)
    have h₃ : C ◁ (κ x (-w)).inv.app W ≫ ((E x).iso γ C W).hom =
        (ρ x γ w * q x γ : k) • (κ x γ).inv.app (C ⊗ W) := by
      have h₄ : (((↑(q x γ)⁻¹ : k) • 𝟙 C) ⊗ₘ (κ x (-w)).inv.app W) =
          (↑(q x γ)⁻¹ : k) • (C ◁ (κ x (-w)).inv.app W) := by
        simp [MonoidalCategory.tensorHom_def]
      have h₅ := congr((q x γ : k) • $((congrArg (· ≫ _) h₄).symm.trans h))
      rw [Linear.smul_comp, smul_smul, Units.mul_inv, one_smul, smul_smul, mul_comm] at h₅
      exact h₅
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
    refine (congrArg (_ • ·) h₃).trans ?_
    rw [smul_smul]
    congr 1
    simp [mul_comm, mul_left_comm]
  -- irreducible representations
  have hs (V : FDComod.{u, u} k S) [Simple V] (a a' : 𝟭 (FDComod.{u, u} k S) ≅ 𝟭 _) :
      ∃ r : kˣ, a.inv.app V = (r : k) • a'.inv.app V := by
    obtain ⟨r, hr⟩ := exists_app_eq_smul a.symm V
    obtain ⟨r', hr'⟩ := exists_app_eq_smul a'.symm V
    refine ⟨r * r'⁻¹, hr.trans ?_⟩
    change _ = _ • a'.symm.hom.app V
    rw [hr', smul_smul]
    simp
  have h₁' (b : B) (γ : Γ) {y : Γ} (V W : FDComod.{u, u} k S) [Simple W] (hV : P b V)
      (hy : weightSpace ψ V y = ⊤) : ∃ r : kˣ, ((κ b γ).inv.app V ⊗ₘ (κ b (γ + y)).inv.app W) ≫
        c (φ γ b) V W = (r : k) • (κ b γ).inv.app (V ⊗ W) := by
    obtain ⟨y', hy', h⟩ := h₁ b V hV
    obtain ⟨r, hr, h⟩ := h γ W
    by_cases h₀ : 𝟙 V = 0
    · have hz (f : V ⊗ W ⟶ V ⊗ W) : f = 0 := by
        rw [← Category.id_comp f, ← id_tensorHom_id, h₀, tensorHom_id,
          MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
      exact ⟨1, (hz _).trans (hz _).symm⟩
    · obtain rfl := weight_eq_of_hom_ne_zero hy hy' h₀
      rw [hE] at h
      exact ⟨.mk0 r hr, inv_tensor_comp h⟩
  refine ⟨A, fun b W => ?_, fun V => (∃ y, weightSpace ψ V y = ⊤) ∧ (∀ b, P b V) ∧
    ∀ b γ b' γ', φ γ b = φ γ' b' → ∃ r : kˣ, (κ b γ).inv.app V = (r : k) • (κ b' γ').inv.app V,
    fun V _ => ⟨hψ V, fun b => hP b V, fun b γ b' γ' _ => hs V _ _⟩,
    fun V W _ ⟨⟨y, hy⟩, hV, hV'⟩ => ⟨⟨?_, fun b => hP' b V W (hV b), fun b γ b' γ' h => ?_⟩,
      y, hy, fun b => ?_⟩⟩
  · rw [hA₁]
    refine (congrArg (· ≫ c b C W) (id_tensorHom C _)).trans ?_
    refine Functor.hom_ext_of_sums (F := tensorLeft C) (P := {U : FDComod.{u, u} k S // Simple U})
      (e := Subtype.val) (fun V => ?_) fun ⟨U, hU⟩ i => ?_
    · obtain ⟨m, T, i, p, hT, h⟩ := SatakeTheory.exists_simple_sum V
      exact ⟨m, fun j => ⟨T j, hT j⟩, i, p, h⟩
    · obtain ⟨w, hw⟩ := hψ U
      have h₃ : C ◁ i ≫ c b C W = c b C U ≫ C ◁ i := by
        have h := (E b).natural 0 (𝟙 C) (show U ⟶ W from i)
        rwa [hE, hE, hφ₀, id_tensorHom] at h
      have h₄ : i ≫ (A (φ l b)).hom.app W = (A (φ l b)).hom.app U ≫ i := (A _).hom.naturality i
      have h₅ : C ◁ i ≫ (A b).hom.app (C ⊗ W) = (A b).hom.app (C ⊗ U) ≫ C ◁ i :=
        (A _).hom.naturality _
      change C ◁ i ≫ C ◁ _ ≫ _ = C ◁ i ≫ _
      rw [← whiskerLeft_comp_assoc, h₄, whiskerLeft_comp_assoc, h₃, h₅, ← key b hw, Category.assoc]
  · obtain ⟨w, hw⟩ := hψ W
    exact ⟨y + w, weightSpace_tensorObj_eq_top hy hw⟩
  · have h' := h₁' b' γ' V W (hV b') hy
    rw [← h] at h'
    exact exists_eq_smul (hV' b γ b' γ' h) (hs W _ _) (h₁' b γ V W (hV b) hy) h'
  · obtain ⟨w, hw⟩ := hψ W
    obtain ⟨r, hr⟩ := h₁' (φ (y + w) b) (-(y + w)) V W (hV _) hy
    rw [hφ₁, neg_add_cancel, hφ₀] at hr
    refine exists_eq_smul (f' := (κ _ _).inv.app V) (g' := (κ _ _).inv.app W) ?_ ?_
      ⟨1, (one_smul _ _).symm⟩ ⟨r * (t (φ (y + w) b) (y + w))⁻¹, hr.trans ?_⟩
    · obtain ⟨r', hr'⟩ := hV' (φ y b) (-y) (φ (y + w) b) (-(y + w)) (by
        rw [hφ₁, hφ₁, neg_add_cancel, neg_add_cancel])
      refine ⟨t (φ y b) y * r', (hA b y V hy).trans ?_⟩
      rw [Units.val_mul, mul_smul, ← hr']
      rfl
    · obtain ⟨r', hr'⟩ := hs W (κ (φ w (φ y b)) (-w)) (κ (φ (y + w) b) (-(y + w) + y))
      refine ⟨t (φ w (φ y b)) w * r', (hA (φ y b) w W hw).trans ?_⟩
      rw [Units.val_mul, mul_smul, ← hr']
      rfl
    · rw [hA b (y + w) _ (weightSpace_tensorObj_eq_top hy hw), smul_smul]
      simp

end MainEquivalence

end
