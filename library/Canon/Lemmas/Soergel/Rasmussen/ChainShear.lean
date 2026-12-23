import Canon.Lemmas.Soergel.Rasmussen.PageCriterion
import Canon.Lemmas.Soergel.Shear
import Canon.Soergel.Tensor

/-!
# Composition, the sign twist and the shear on Koszul chains

Homogeneous chain maps between the Koszul complexes of complexes of graded bimodules
(`Soergel.BimoduleComplex.ChainHom`) compose, and the property of inducing isomorphisms on
triply graded homology, stated on representatives (`ChainHom.IsTripleIso`), is stable under
composition for maps that commute up to a unit with the differentials of the complexes. Two
invertible examples are given: the sign operator of a complex, applied to every member of a
chain, and the shear of the last two variables `x`, `y`, the operator `1 - E_y ι_x` of exterior
multiplication by the generator of `y` after contraction with the generator of `x`, which
intertwines the Koszul differential of `M` with that of `M.shear`.

## Main definitions and results

* `Soergel.BimoduleComplex.ChainHom.comp`, `ChainHom.IsTripleIso.comp`,
  `ChainHom.isTripleIso_of_inverse`.
* `Soergel.BimoduleComplex.signHom`, with `signHom_vert`, `signHom_vertSigned`,
  `signHom_dMinus`, `signHom_isTripleIso`.
* `Soergel.BimoduleComplex.chainShear`, `chainUnshear`, inverse to each other, with
  `chainShear_vert`, `chainUnshear_vert`, `chainShear_isTripleIso`, `chainUnshear_isTripleIso`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n n' n'' : ℕ}

/-! ### Composition -/

/-- The composition of two homogeneous chain maps. -/
def ChainHom.comp {M : BimoduleComplex k n} {M' : BimoduleComplex k n'}
    {M'' : BimoduleComplex k n''} {i₀ p₀ b₀ i₁ p₁ b₁ : ℤ} (Ψ : ChainHom M' M'' i₁ p₁ b₁)
    (Φ : ChainHom M M' i₀ p₀ b₀) : ChainHom M M'' (i₀ + i₁) (p₀ + p₁) (b₀ + b₁) where
  toFun := Ψ.toFun ∘ₗ Φ.toFun
  mem i p b f hf :=
    Ψ.mem' (add_assoc i i₀ i₁) (add_assoc p p₀ p₁) (add_assoc b b₀ b₁) (Φ.mem i p b f hf)
  comm f := by
    rw [LinearMap.comp_apply, Ψ.comm, Φ.comm, LinearMap.comp_apply]

/-- A homogeneous chain map that commutes up to a unit with the differentials of the complexes
maps the representatives of the classes of triply graded homology to such representatives. -/
theorem ChainHom.mem_tripleCycles_of_vert {M : BimoduleComplex k n} {M' : BimoduleComplex k n'}
    {i₀ p₀ b₀ : ℤ} (Φ : ChainHom M M' i₀ p₀ b₀) (u : kˣ)
    (hu : ∀ f, Φ.toFun (M.vert f) = (u : k) • M'.vert (Φ.toFun f)) {i p b i' p' b' : ℤ}
    (hi : i + i₀ = i') (hp : p + p₀ = p') (hb : b + b₀ = b') {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.tripleCycles i p b) : Φ.toFun f ∈ M'.tripleCycles i' p' b' := by
  obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.mp hf
  refine Submodule.mem_inf.mpr ⟨Φ.mem_cycles hi hp hb hf1, ?_⟩
  have h1 : Φ.toFun (M.vert f) ∈ M'.hochschildBoundaries i' p' (b' + 1) :=
    Φ.mem_boundaries hi hp (by omega) hf2
  have h2 : M'.vert (Φ.toFun f) = ((u⁻¹ : kˣ) : k) • Φ.toFun (M.vert f) := by
    rw [hu, smul_smul, Units.inv_mul, one_smul]
  show M'.vert (Φ.toFun f) ∈ M'.hochschildBoundaries i' p' (b' + 1)
  rw [h2]
  exact Submodule.smul_mem _ _ h1

/-- A homogeneous chain map that commutes up to a unit with the differentials of the complexes
maps the representatives of the zero class of triply graded homology to such
representatives. -/
theorem ChainHom.mem_tripleBoundaries_of_vert {M : BimoduleComplex k n}
    {M' : BimoduleComplex k n'} {i₀ p₀ b₀ : ℤ} (Φ : ChainHom M M' i₀ p₀ b₀) (u : kˣ)
    (hu : ∀ f, Φ.toFun (M.vert f) = (u : k) • M'.vert (Φ.toFun f)) {i p b i' p' b' : ℤ}
    (hi : i + i₀ = i') (hp : p + p₀ = p') (hb : b + b₀ = b') {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.tripleBoundaries i p b) : Φ.toFun f ∈ M'.tripleBoundaries i' p' b' := by
  obtain ⟨β, hβ, _, ⟨g, hg, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hf
  refine Submodule.mem_sup.mpr ⟨Φ.toFun β, Φ.mem_boundaries hi hp hb hβ,
    M'.vert ((u : k) • Φ.toFun g), ⟨_, Submodule.smul_mem _ _
      (Φ.mem_cycles hi hp (by omega) hg), rfl⟩, ?_⟩
  rw [map_add, hu, map_smul]

/-- A composition of maps that induce isomorphisms on triply graded homology induces
isomorphisms; both maps are assumed to commute with the differentials of the complexes up to a
unit, so that they map the representatives of the classes, and of the zero class, to such
representatives. -/
theorem ChainHom.IsTripleIso.comp {M : BimoduleComplex k n} {M' : BimoduleComplex k n'}
    {M'' : BimoduleComplex k n''} {i₀ p₀ b₀ i₁ p₁ b₁ : ℤ} {Ψ : ChainHom M' M'' i₁ p₁ b₁}
    {Φ : ChainHom M M' i₀ p₀ b₀} (hΨ : Ψ.IsTripleIso) (hΦ : Φ.IsTripleIso) (u u' : kˣ)
    (hu : ∀ f, Φ.toFun (M.vert f) = (u : k) • M'.vert (Φ.toFun f))
    (hu' : ∀ f, Ψ.toFun (M'.vert f) = (u' : k) • M''.vert (Ψ.toFun f)) :
    (Ψ.comp Φ).IsTripleIso := by
  refine ⟨fun i p b f hf hΨΦf => ?_, fun i p b g hg => ?_⟩
  · refine hΦ.inj i p b f hf (hΨ.inj _ _ _ _ (Φ.mem_tripleCycles_of_vert u hu rfl rfl rfl hf) ?_)
    rw [add_assoc, add_assoc, add_assoc]
    exact hΨΦf
  · rw [← add_assoc, ← add_assoc, ← add_assoc] at hg ⊢
    obtain ⟨f', hf', hgf'⟩ := hΨ.surj _ _ _ g hg
    obtain ⟨f, hf, hff⟩ := hΦ.surj i p b f' hf'
    refine ⟨f, hf, ?_⟩
    have e : g - (Ψ.comp Φ).toFun f = (g - Ψ.toFun f') + Ψ.toFun (f' - Φ.toFun f) := by
      rw [map_sub]
      change g - Ψ.toFun (Φ.toFun f) = _
      abel
    rw [e]
    exact add_mem hgf' (Ψ.mem_tripleBoundaries_of_vert u' hu' rfl rfl rfl hff)

/-- A homogeneous chain map with a two-sided inverse that is a homogeneous chain map of the
opposite degree and commutes up to a unit with the differentials of the complexes induces
isomorphisms on triply graded homology. -/
theorem ChainHom.isTripleIso_of_inverse {M : BimoduleComplex k n} {M' : BimoduleComplex k n'}
    {i₀ p₀ b₀ i₁ p₁ b₁ : ℤ} (Φ : ChainHom M M' i₀ p₀ b₀) (Ψ : ChainHom M' M i₁ p₁ b₁)
    (hi : i₀ + i₁ = 0) (hp : p₀ + p₁ = 0) (hb : b₀ + b₁ = 0) (u : kˣ)
    (hu : ∀ g, Ψ.toFun (M'.vert g) = (u : k) • M.vert (Ψ.toFun g))
    (hΨΦ : ∀ f, Ψ.toFun (Φ.toFun f) = f) (hΦΨ : ∀ g, Φ.toFun (Ψ.toFun g) = g) :
    Φ.IsTripleIso := by
  refine ⟨fun i p b f _ hΦf => ?_, fun i p b g hg => ?_⟩
  · have h := Ψ.mem_tripleBoundaries_of_vert u hu (i' := i) (p' := p) (b' := b) (by omega)
      (by omega) (by omega) hΦf
    rwa [hΨΦ] at h
  · refine ⟨Ψ.toFun g, Ψ.mem_tripleCycles_of_vert u hu (by omega) (by omega) (by omega) hg, ?_⟩
    rw [hΦΨ, sub_self]
    exact zero_mem _

/-! ### The sign twist -/

/-- The sign operator of a complex, multiplication by `(-1)^b` on the part of homological
degree `b`, applied to every member of a chain. -/
def signHom (M : BimoduleComplex k n) : ChainHom M M 0 0 0 where
  toFun := M.sign.compLeft (Finset (Fin n))
  mem i p b f hf := by
    rw [add_zero, add_zero, add_zero]
    rw [mem_koszulChains] at hf ⊢
    intro I
    refine ⟨fun hI => M.sign_mem ((hf I).1 hI), fun hI => ?_⟩
    rw [LinearMap.compLeft_apply, Function.comp_apply, (hf I).2 hI, map_zero]
  comm f := by
    refine koszulDiff_compLeft _ _ (fun i => ?_) f
    rw [LinearMap.comp_sub, LinearMap.sub_comp, M.sign_comp_xl, M.sign_comp_xr]

theorem signHom_apply (M : BimoduleComplex k n) (f : Finset (Fin n) → M.carrier)
    (I : Finset (Fin n)) : M.signHom.toFun f I = M.sign (f I) :=
  rfl

/-- The sign twist is an involution. -/
theorem signHom_signHom (M : BimoduleComplex k n) (f : Finset (Fin n) → M.carrier) :
    M.signHom.toFun (M.signHom.toFun f) = f := by
  funext I
  rw [signHom_apply, signHom_apply]
  exact LinearMap.congr_fun M.sign_comp_sign (f I)

/-- The sign twist anticommutes with the differential of the complex. -/
theorem signHom_vert (M : BimoduleComplex k n) (f : Finset (Fin n) → M.carrier) :
    M.signHom.toFun (M.vert f) = -M.vert (M.signHom.toFun f) := by
  funext I
  rw [signHom_apply, vert_apply, Pi.neg_apply, vert_apply, signHom_apply]
  exact LinearMap.congr_fun M.sign_comp_d (f I)

/-- The sign twist anticommutes with the signed differential of the complex. -/
theorem signHom_vertSigned (M : BimoduleComplex k n) (f : Finset (Fin n) → M.carrier) :
    M.signHom.toFun (M.vertSigned f) = -M.vertSigned (M.signHom.toFun f) := by
  funext I
  rw [signHom_apply, vertSigned_apply, Pi.neg_apply, vertSigned_apply, signHom_apply, map_zsmul,
    ← smul_neg]
  congr 1
  exact LinearMap.congr_fun M.sign_comp_d (f I)

/-- The sign twist commutes with the exterior multiplication by the operators `π_i`. -/
theorem signHom_dMinus (M : BimoduleComplex k n) (N : ℕ) (f : Finset (Fin n) → M.carrier) :
    M.signHom.toFun (M.dMinus N f) = M.dMinus N (M.signHom.toFun f) := by
  have hc : ∀ i v, M.sign (M.arcOp N i v) = M.arcOp N i (M.sign v) := fun i v =>
    LinearMap.congr_fun (M.commute_arcOp N (g := M.sign) (i := i) (M.sign_comp_xl i)
      (M.sign_comp_xr i)) v
  exact (koszulWedge_compLeft_of_comm (M.arcOp N) (M.arcOp N) M.sign hc f).symm

/-- The sign twist induces isomorphisms on triply graded homology: it is an involution. -/
theorem signHom_isTripleIso (M : BimoduleComplex k n) : M.signHom.IsTripleIso :=
  M.signHom.isTripleIso_of_inverse M.signHom (add_zero 0) (add_zero 0) (add_zero 0) (-1)
    (fun g => by rw [signHom_vert, Units.val_neg, Units.val_one, neg_smul, one_smul])
    M.signHom_signHom M.signHom_signHom

/-! ### Contraction and exterior multiplication by a generator -/

section Families

variable {V : Type} [AddCommGroup V] [Module k V]

/-- The family of endomorphisms that is the identity at the index `x` and zero elsewhere. -/
def unitFamily (V : Type) [AddCommGroup V] [Module k V] (x : Fin n) : Fin n → V →ₗ[k] V :=
  fun i => if i = x then LinearMap.id else 0

theorem unitFamily_self (x : Fin n) : unitFamily (k := k) V x x = LinearMap.id :=
  if_pos rfl

theorem unitFamily_of_ne {x i : Fin n} (h : i ≠ x) : unitFamily (k := k) V x i = 0 :=
  if_neg h

/-- Every endomorphism commutes with the members of a unit family. -/
theorem comp_unitFamily_comm (g : V →ₗ[k] V) (x i : Fin n) :
    g ∘ₗ unitFamily (k := k) V x i = unitFamily (k := k) V x i ∘ₗ g := by
  by_cases h : i = x
  · subst h
    rw [unitFamily_self, LinearMap.comp_id, LinearMap.id_comp]
  · rw [unitFamily_of_ne h, LinearMap.comp_zero, LinearMap.zero_comp]

/-- The contraction with the generator of the index `x`: the value at a set `J` without `x` is
the value at `J ∪ {x}`, up to the Koszul sign, and the value at a set with `x` is zero. -/
theorem koszulDiff_unitFamily_apply (x : Fin n) (f : Finset (Fin n) → V) (J : Finset (Fin n)) :
    koszulDiff (unitFamily (k := k) V x) f J =
      if x ∈ J then 0 else koszulSign J x • f (insert x J) := by
  rw [koszulDiff_apply']
  by_cases hx : x ∈ J
  · rw [if_pos hx]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hne : i ≠ x := fun h => (Finset.mem_compl.mp hi) (h ▸ hx)
    rw [unitFamily_of_ne hne, LinearMap.zero_apply, smul_zero]
  · rw [if_neg hx, Finset.sum_eq_single x]
    · rw [unitFamily_self, LinearMap.id_apply]
    · intro i _ hi
      rw [unitFamily_of_ne hi, LinearMap.zero_apply, smul_zero]
    · intro h
      exact absurd (Finset.mem_compl.mpr hx) h

/-- The exterior multiplication by the generator of the index `y`: the value at a set `I` with
`y` is the value at `I ∖ {y}`, up to the Koszul sign, and the value at a set without `y` is
zero. -/
theorem koszulWedge_unitFamily_apply (y : Fin n) (f : Finset (Fin n) → V) (I : Finset (Fin n)) :
    koszulWedge (unitFamily (k := k) V y) f I =
      if y ∈ I then koszulSign I y • f (I.erase y) else 0 := by
  rw [koszulWedge_apply]
  by_cases hy : y ∈ I
  · rw [if_pos hy, Finset.sum_eq_single y]
    · rw [unitFamily_self, LinearMap.id_apply]
    · intro i _ hi
      rw [unitFamily_of_ne hi, LinearMap.zero_apply, smul_zero]
    · intro h
      exact absurd hy h
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hne : i ≠ y := fun h => hy (h ▸ hi)
    rw [unitFamily_of_ne hne, LinearMap.zero_apply, smul_zero]

/-- The Koszul differential is additive in the family of endomorphisms. -/
theorem koszulDiff_add_family (θ θ' : Fin n → V →ₗ[k] V) (f : Finset (Fin n) → V) :
    koszulDiff (fun i => θ i + θ' i) f = koszulDiff θ f + koszulDiff θ' f := by
  funext J
  simp only [Pi.add_apply, koszulDiff_apply', LinearMap.add_apply, smul_add,
    Finset.sum_add_distrib]

/-- The contractions with two families of endomorphisms that commute with themselves and with
each other anticommute. -/
theorem koszulDiff_koszulDiff_add (θ θ' : Fin n → V →ₗ[k] V)
    (hθ : ∀ i j, θ i ∘ₗ θ j = θ j ∘ₗ θ i) (hθ' : ∀ i j, θ' i ∘ₗ θ' j = θ' j ∘ₗ θ' i)
    (h : ∀ i j, θ i ∘ₗ θ' j = θ' j ∘ₗ θ i) (f : Finset (Fin n) → V) :
    koszulDiff θ (koszulDiff θ' f) + koszulDiff θ' (koszulDiff θ f) = 0 := by
  have hsum : ∀ i j, (θ i + θ' i) ∘ₗ (θ j + θ' j) = (θ j + θ' j) ∘ₗ (θ i + θ' i) := by
    intro i j
    rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, LinearMap.add_comp,
      LinearMap.comp_add, LinearMap.comp_add, hθ i j, hθ' i j, h i j, ← h j i]
    abel
  have h0 := koszulDiff_koszulDiff (fun i => θ i + θ' i) hsum f
  rw [koszulDiff_add_family θ θ' f, map_add, koszulDiff_add_family, koszulDiff_add_family,
    koszulDiff_koszulDiff θ hθ, koszulDiff_koszulDiff θ' hθ', zero_add, add_zero] at h0
  rw [add_comm]
  exact h0

/-- The contraction with the generator of `x` anticommutes with the exterior multiplication by
the generator of another index `y`. -/
theorem koszulDiff_koszulWedge_unitFamily {x y : Fin n} (hxy : x ≠ y)
    (f : Finset (Fin n) → V) :
    koszulDiff (unitFamily (k := k) V x) (koszulWedge (unitFamily (k := k) V y) f) =
      -koszulWedge (unitFamily (k := k) V y) (koszulDiff (unitFamily (k := k) V x) f) := by
  have h := koszulDiff_koszulWedge_add (unitFamily (k := k) V x) (unitFamily (k := k) V y)
    (fun i j => comp_unitFamily_comm (unitFamily (k := k) V x i) y j) f
  have h0 : (fun I => ∑ i, unitFamily (k := k) V x i (unitFamily (k := k) V y i (f I))) = 0 := by
    funext I
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = y
    · have hne : i ≠ x := fun h => hxy (h.symm.trans hi)
      rw [unitFamily_of_ne hne, LinearMap.zero_apply]
    · rw [unitFamily_of_ne hi, LinearMap.zero_apply, map_zero]
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The anticommutator of the contraction with a family `θ` and the exterior multiplication by
the generator of the index `y` is the operator `θ y`, applied to every member of a chain. -/
theorem koszulDiff_koszulWedge_unitFamily_add (θ : Fin n → V →ₗ[k] V) (y : Fin n)
    (f : Finset (Fin n) → V) :
    koszulDiff θ (koszulWedge (unitFamily (k := k) V y) f) +
        koszulWedge (unitFamily (k := k) V y) (koszulDiff θ f) =
      (θ y).compLeft (Finset (Fin n)) f := by
  rw [koszulDiff_koszulWedge_add θ (unitFamily (k := k) V y)
    (fun i j => comp_unitFamily_comm (θ i) y j)]
  funext I
  rw [Finset.sum_eq_single y]
  · rw [unitFamily_self, LinearMap.id_apply]
    rfl
  · intro i _ hi
    rw [unitFamily_of_ne hi, LinearMap.zero_apply, map_zero]
  · intro h
    exact absurd (Finset.mem_univ y) h

/-- The operator `E_y ι_x`, exterior multiplication by the generator of `y` after contraction
with the generator of another index `x`, squares to zero. -/
theorem koszulWedge_koszulDiff_unitFamily_sq {x y : Fin n} (hxy : x ≠ y)
    (f : Finset (Fin n) → V) :
    koszulWedge (unitFamily (k := k) V y) (koszulDiff (unitFamily (k := k) V x)
      (koszulWedge (unitFamily (k := k) V y) (koszulDiff (unitFamily (k := k) V x) f))) = 0 := by
  rw [koszulDiff_koszulWedge_unitFamily hxy, map_neg,
    koszulWedge_koszulWedge _ (fun i j => comp_unitFamily_comm (unitFamily (k := k) V y i) y j),
    neg_zero]

/-- The operator `E_y ι_x` commutes with the maps applied to every member of a chain. -/
theorem koszulWedge_koszulDiff_unitFamily_compLeft (g : V →ₗ[k] V) (x y : Fin n)
    (f : Finset (Fin n) → V) :
    koszulWedge (unitFamily (k := k) V y) (koszulDiff (unitFamily (k := k) V x)
        (g.compLeft (Finset (Fin n)) f)) =
      g.compLeft (Finset (Fin n))
        (koszulWedge (unitFamily (k := k) V y) (koszulDiff (unitFamily (k := k) V x) f)) := by
  rw [koszulDiff_compLeft _ g (fun i => comp_unitFamily_comm g x i)]
  exact koszulWedge_compLeft_of_comm _ _ g
    (fun i v => LinearMap.congr_fun (comp_unitFamily_comm g y i) v) _

/-- The value of `E_y ι_x` at a set without `y` is zero. -/
theorem koszulWedge_koszulDiff_unitFamily_apply_of_notMem (x : Fin n) {y : Fin n}
    (f : Finset (Fin n) → V) {I : Finset (Fin n)} (hy : y ∉ I) :
    koszulWedge (unitFamily (k := k) V y) (koszulDiff (unitFamily (k := k) V x) f) I = 0 := by
  rw [koszulWedge_unitFamily_apply, if_neg hy]

/-- The operator `E_y ι_x` kills the chains that vanish at the sets without `y`. -/
theorem koszulWedge_koszulDiff_unitFamily_eq_zero {x y : Fin n} (hxy : x ≠ y)
    (f : Finset (Fin n) → V) (hf : ∀ S, y ∉ S → f S = 0) :
    koszulWedge (unitFamily (k := k) V y) (koszulDiff (unitFamily (k := k) V x) f) = 0 := by
  funext I
  rw [koszulWedge_unitFamily_apply, koszulDiff_unitFamily_apply, Pi.zero_apply]
  by_cases hy : y ∈ I
  · rw [if_pos hy]
    by_cases hx : x ∈ I.erase y
    · rw [if_pos hx, smul_zero]
    · rw [if_neg hx, hf, smul_zero, smul_zero]
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hxy h.symm
      · exact Finset.notMem_erase y I h
  · rw [if_neg hy]

/-- The operators `1 + E_y ι_x` and `1 - E_y ι_x` are inverse to each other. -/
theorem add_koszulWedge_koszulDiff_unitFamily_sub {x y : Fin n} (hxy : x ≠ y)
    (f : Finset (Fin n) → V) :
    f - koszulWedge (unitFamily (k := k) V y) (koszulDiff (unitFamily (k := k) V x) f) +
        koszulWedge (unitFamily (k := k) V y) (koszulDiff (unitFamily (k := k) V x)
          (f - koszulWedge (unitFamily (k := k) V y)
            (koszulDiff (unitFamily (k := k) V x) f))) = f := by
  rw [map_sub, map_sub, koszulWedge_koszulDiff_unitFamily_sq hxy, sub_zero, sub_add_cancel]

/-- The operators `1 - E_y ι_x` and `1 + E_y ι_x` are inverse to each other. -/
theorem sub_koszulWedge_koszulDiff_unitFamily_add {x y : Fin n} (hxy : x ≠ y)
    (f : Finset (Fin n) → V) :
    f + koszulWedge (unitFamily (k := k) V y) (koszulDiff (unitFamily (k := k) V x) f) -
        koszulWedge (unitFamily (k := k) V y) (koszulDiff (unitFamily (k := k) V x)
          (f + koszulWedge (unitFamily (k := k) V y)
            (koszulDiff (unitFamily (k := k) V x) f))) = f := by
  rw [map_add, map_add, koszulWedge_koszulDiff_unitFamily_sq hxy, add_zero, add_sub_cancel_right]

end Families

/-- The operator `E_y ι_x` preserves the tridegree of the Koszul chains. -/
theorem koszulWedge_koszulDiff_unitFamily_mem_koszulChains (M : BimoduleComplex k n)
    (x y : Fin n) {i p b : ℤ} {f : Finset (Fin n) → M.carrier} (hf : f ∈ M.koszulChains i p b) :
    koszulWedge (unitFamily (k := k) M.carrier y) (koszulDiff (unitFamily (k := k) M.carrier x) f) ∈
      M.koszulChains i p b := by
  rw [mem_koszulChains] at hf ⊢
  intro I
  rw [koszulWedge_unitFamily_apply, koszulDiff_unitFamily_apply]
  by_cases hy : y ∈ I
  · rw [if_pos hy]
    by_cases hx : x ∈ I.erase y
    · rw [if_pos hx, smul_zero]
      exact ⟨fun _ => zero_mem _, fun _ => rfl⟩
    · rw [if_neg hx]
      have hcard : (insert x (I.erase y)).card = I.card := by
        rw [Finset.card_insert_of_notMem hx, Finset.card_erase_add_one hy]
      refine ⟨fun hI => zsmul_mem (zsmul_mem ((hf _).1 (by rw [hcard]; exact hI)) _) _,
        fun hI => ?_⟩
      rw [(hf _).2 (by rw [hcard]; exact hI), smul_zero, smul_zero]
  · rw [if_neg hy]
    exact ⟨fun _ => zero_mem _, fun _ => rfl⟩

/-! ### The shear on chains -/

/-- The Koszul differential of `M.shear`: that of `M`, plus the operator `m ↦ y m - m y` of the
last variable `y` applied to the contraction with the generator of the last but one
variable `x`. -/
theorem shear_hochschildDiff (M : BimoduleComplex k (n + 2))
    (f : Finset (Fin (n + 2)) → M.carrier) :
    M.shear.hochschildDiff f = M.hochschildDiff f +
      (M.theta (Fin.last (n + 1))).compLeft (Finset (Fin (n + 2)))
        (koszulDiff (unitFamily (k := k) M.carrier (Fin.last n).castSucc) f) := by
  have h1 : M.shear.theta = fun p => M.theta p +
      (if p = (Fin.last n).castSucc then (1 : k) else 0) • M.theta (Fin.last (n + 1)) :=
    funext fun p => shear_theta M p
  rw [hochschildDiff_eq, hochschildDiff_eq, h1, koszulDiff_add_family]
  congr 1
  funext J
  rw [LinearMap.compLeft_apply, Function.comp_apply, koszulDiff_apply', koszulDiff_apply',
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  congr 1
  by_cases hi : i = (Fin.last n).castSucc
  · rw [if_pos hi, one_smul, hi, unitFamily_self, LinearMap.id_apply]
  · rw [if_neg hi, zero_smul, unitFamily_of_ne hi, LinearMap.zero_apply, map_zero]

/-- The shear `1 - E_y ι_x` intertwines the Koszul differential of `M` with that
of `M.shear`. -/
theorem shear_hochschildDiff_sub (M : BimoduleComplex k (n + 2))
    (f : Finset (Fin (n + 2)) → M.carrier) :
    M.shear.hochschildDiff (f - koszulWedge (unitFamily (k := k) M.carrier (Fin.last (n + 1)))
        (koszulDiff (unitFamily (k := k) M.carrier (Fin.last n).castSucc) f)) =
      M.hochschildDiff f - koszulWedge (unitFamily (k := k) M.carrier (Fin.last (n + 1)))
        (koszulDiff (unitFamily (k := k) M.carrier (Fin.last n).castSucc)
          (M.hochschildDiff f)) := by
  have hxy : (Fin.last n).castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne
  have hθ : ∀ i j, M.theta i ∘ₗ M.theta j = M.theta j ∘ₗ M.theta i := fun i j =>
    LinearMap.ext fun m => M.theta_comm_apply i j m
  -- the contraction with the generator of `x` kills `E_y ι_x f`
  have e1 : koszulDiff (unitFamily (k := k) M.carrier (Fin.last n).castSucc)
      (koszulWedge (unitFamily (k := k) M.carrier (Fin.last (n + 1)))
        (koszulDiff (unitFamily (k := k) M.carrier (Fin.last n).castSucc) f)) = 0 := by
    rw [koszulDiff_koszulWedge_unitFamily hxy,
      koszulDiff_koszulDiff _
        (fun i j => comp_unitFamily_comm (unitFamily (k := k) M.carrier _ i) _ j),
      map_zero, neg_zero]
  -- the Koszul differential of `E_y ι_x f`
  have e2 := koszulDiff_koszulWedge_unitFamily_add M.theta (Fin.last (n + 1))
    (koszulDiff (unitFamily (k := k) M.carrier (Fin.last n).castSucc) f)
  -- contractions anticommute
  have e3 := koszulDiff_koszulDiff_add M.theta
    (unitFamily (k := k) M.carrier (Fin.last n).castSucc) hθ
    (fun i j => comp_unitFamily_comm (unitFamily (k := k) M.carrier _ i) _ j)
    (fun i j => comp_unitFamily_comm (M.theta i) _ j) f
  have e4 : koszulDiff M.theta
      (koszulDiff (unitFamily (k := k) M.carrier (Fin.last n).castSucc) f) =
      -koszulDiff (unitFamily (k := k) M.carrier (Fin.last n).castSucc) (koszulDiff M.theta f) :=
    eq_neg_of_add_eq_zero_left e3
  rw [shear_hochschildDiff, map_sub, map_sub, e1, sub_zero, hochschildDiff_eq]
  rw [e4, map_neg] at e2
  rw [← e2]
  abel

/-- The shear on Koszul chains over `n + 2` variables, `x` the last but one and `y` the last
variable: `1 - E_y ι_x`, exterior multiplication by the generator of `y` after contraction with
the generator of `x`. It intertwines the Koszul differential of `M` with that of `M.shear`,
whose operator `m ↦ x m - m x` is the sum of those of `x` and `y` on `M`. -/
def chainShear (M : BimoduleComplex k (n + 2)) : ChainHom M M.shear 0 0 0 where
  toFun := LinearMap.id -
    koszulWedge (unitFamily M.carrier (Fin.last (n + 1))) ∘ₗ
      koszulDiff (unitFamily M.carrier (Fin.last n).castSucc)
  mem i p b f hf := by
    rw [add_zero, add_zero, add_zero]
    exact sub_mem hf (koszulWedge_koszulDiff_unitFamily_mem_koszulChains M _ _ hf)
  comm f := by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.id_apply,
      LinearMap.comp_apply, LinearMap.comp_apply]
    exact shear_hochschildDiff_sub M f

/-- The inverse shear `1 + E_y ι_x`, from the Koszul chains of `M.shear` to those of `M`. -/
def chainUnshear (M : BimoduleComplex k (n + 2)) : ChainHom M.shear M 0 0 0 where
  toFun := LinearMap.id +
    koszulWedge (unitFamily M.carrier (Fin.last (n + 1))) ∘ₗ
      koszulDiff (unitFamily M.carrier (Fin.last n).castSucc)
  mem i p b f hf := by
    rw [add_zero, add_zero, add_zero]
    exact add_mem hf (koszulWedge_koszulDiff_unitFamily_mem_koszulChains M _ _ hf)
  comm f := by
    have hxy : (Fin.last n).castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne
    have h1 := shear_hochschildDiff_sub M
      (f + koszulWedge (unitFamily (k := k) M.carrier (Fin.last (n + 1)))
        (koszulDiff (unitFamily (k := k) M.carrier (Fin.last n).castSucc) f))
    rw [sub_koszulWedge_koszulDiff_unitFamily_add hxy] at h1
    have h2 := add_koszulWedge_koszulDiff_unitFamily_sub (k := k) hxy (M.hochschildDiff
      (f + koszulWedge (unitFamily (k := k) M.carrier (Fin.last (n + 1)))
        (koszulDiff (unitFamily (k := k) M.carrier (Fin.last n).castSucc) f)))
    rw [← h1] at h2
    exact h2.symm

/-- The inverse shear after the shear is the identity. -/
theorem chainUnshear_chainShear (M : BimoduleComplex k (n + 2))
    (f : Finset (Fin (n + 2)) → M.carrier) : M.chainUnshear.toFun (M.chainShear.toFun f) = f :=
  add_koszulWedge_koszulDiff_unitFamily_sub (Fin.castSucc_lt_last _).ne f

/-- The shear after the inverse shear is the identity. -/
theorem chainShear_chainUnshear (M : BimoduleComplex k (n + 2))
    (f : Finset (Fin (n + 2)) → M.carrier) : M.chainShear.toFun (M.chainUnshear.toFun f) = f :=
  sub_koszulWedge_koszulDiff_unitFamily_add (Fin.castSucc_lt_last _).ne f

/-- The shear commutes with the differentials of the complexes. -/
theorem chainShear_vert (M : BimoduleComplex k (n + 2)) (f : Finset (Fin (n + 2)) → M.carrier) :
    M.chainShear.toFun (M.vert f) = M.shear.vert (M.chainShear.toFun f) := by
  have h : M.shear.vert (M.chainShear.toFun f) =
      M.vert f - M.vert (koszulWedge (unitFamily (k := k) M.carrier (Fin.last (n + 1)))
        (koszulDiff (unitFamily (k := k) M.carrier (Fin.last n).castSucc) f)) :=
    map_sub M.vert _ _
  rw [h]
  exact congrArg (M.vert f - ·) (koszulWedge_koszulDiff_unitFamily_compLeft M.d _ _ f)

/-- The inverse shear commutes with the differentials of the complexes. -/
theorem chainUnshear_vert (M : BimoduleComplex k (n + 2))
    (f : Finset (Fin (n + 2)) → M.carrier) :
    M.chainUnshear.toFun (M.shear.vert f) = M.vert (M.chainUnshear.toFun f) := by
  have h : M.vert (M.chainUnshear.toFun f) =
      M.vert f + M.vert (koszulWedge (unitFamily (k := k) M.carrier (Fin.last (n + 1)))
        (koszulDiff (unitFamily (k := k) M.carrier (Fin.last n).castSucc) f)) :=
    map_add M.vert _ _
  rw [h]
  exact congrArg (M.vert f + ·) (koszulWedge_koszulDiff_unitFamily_compLeft M.d _ _ f)

/-- The inverse shear fixes the chains that vanish at the sets without the last variable. -/
theorem chainUnshear_apply_of_last (M : BimoduleComplex k (n + 2))
    (f : Finset (Fin (n + 2)) → M.carrier) (hf : ∀ S, Fin.last (n + 1) ∉ S → f S = 0) :
    M.chainUnshear.toFun f = f := by
  have h : M.chainUnshear.toFun f =
      f + koszulWedge (unitFamily (k := k) M.carrier (Fin.last (n + 1)))
        (koszulDiff (unitFamily (k := k) M.carrier (Fin.last n).castSucc) f) :=
    rfl
  rw [h, koszulWedge_koszulDiff_unitFamily_eq_zero (Fin.castSucc_lt_last _).ne f hf, add_zero]

/-- The shear does not change the values at the sets without the last variable. -/
theorem chainShear_apply_up (M : BimoduleComplex k (n + 2))
    (f : Finset (Fin (n + 2)) → M.carrier) (J : Finset (Fin (n + 1))) :
    M.chainShear.toFun f (up J) = f (up J) := by
  have h : M.chainShear.toFun f (up J) =
      f (up J) - koszulWedge (unitFamily (k := k) M.carrier (Fin.last (n + 1)))
        (koszulDiff (unitFamily (k := k) M.carrier (Fin.last n).castSucc) f) (up J) :=
    rfl
  rw [h, koszulWedge_koszulDiff_unitFamily_apply_of_notMem _ f (last_notMem_up J), sub_zero]

/-- The shear induces isomorphisms on triply graded homology: it is invertible. -/
theorem chainShear_isTripleIso (M : BimoduleComplex k (n + 2)) : M.chainShear.IsTripleIso :=
  ChainHom.isTripleIso_of_inverse M.chainShear M.chainUnshear (add_zero 0) (add_zero 0)
    (add_zero 0) 1 (fun g => by rw [Units.val_one, one_smul]; exact M.chainUnshear_vert g)
    M.chainUnshear_chainShear M.chainShear_chainUnshear

/-- The inverse shear induces isomorphisms on triply graded homology: it is invertible. -/
theorem chainUnshear_isTripleIso (M : BimoduleComplex k (n + 2)) :
    M.chainUnshear.IsTripleIso :=
  ChainHom.isTripleIso_of_inverse M.chainUnshear M.chainShear (add_zero 0) (add_zero 0)
    (add_zero 0) 1 (fun g => by rw [Units.val_one, one_smul]; exact M.chainShear_vert g)
    M.chainShear_chainUnshear M.chainUnshear_chainShear

end BimoduleComplex

end Soergel
