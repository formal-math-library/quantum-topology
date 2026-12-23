import Canon.Soergel.HochschildHomology
import Canon.Soergel.Hochschild
import Canon.Soergel.Homotopy

/-!
# Chain maps between Koszul complexes and triply graded homology

The triply graded homology of a complex of graded bimodules is computed in two steps: first the
homology of the Koszul complex of every term, then the cohomology of the maps induced by the
differential.  A linear map between the spaces of Koszul chains of two complexes, possibly over
polynomial rings in different numbers of variables, that commutes with the Koszul differentials
and is homogeneous induces maps on Hochschild homology (`Soergel.BimoduleComplex.ChainHom`).
This file gives two criteria for isomorphisms on triply graded homology:

* `tripleHomology_equiv_of_bijective`: a homogeneous chain map that commutes up to a unit with
  the maps induced by the differentials and is bijective on Hochschild homology;
* `tripleHomology_equiv_of_homotopyEquivalent`: homotopy equivalent complexes have isomorphic
  triply graded homology.
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k]

section ThreeTerm

variable {A₁ A₂ A₃ B₀ B₁ B₂ B₃ : Type}
  [AddCommGroup A₁] [Module k A₁] [AddCommGroup A₂] [Module k A₂] [AddCommGroup A₃] [Module k A₃]
  [AddCommGroup B₀] [Module k B₀] [AddCommGroup B₁] [Module k B₁] [AddCommGroup B₂] [Module k B₂]
  [AddCommGroup B₃] [Module k B₃]

/-- A map of sequences that is split by maps `ψ`, with `φ ψ` homotopic to the identity, induces
an isomorphism between the homologies in the middle. -/
theorem kerRange_equiv_of_retract
    (a₁ : A₁ →ₗ[k] A₂) (a₂ : A₂ →ₗ[k] A₃)
    (b₀ : B₀ →ₗ[k] B₁) (b₁ : B₁ →ₗ[k] B₂) (b₂ : B₂ →ₗ[k] B₃)
    (hb : ∀ x, b₁ (b₀ x) = 0) (hb' : ∀ x, b₂ (b₁ x) = 0)
    (φ₁ : A₁ →ₗ[k] B₁) (φ₂ : A₂ →ₗ[k] B₂) (φ₃ : A₃ →ₗ[k] B₃)
    (ψ₁ : B₁ →ₗ[k] A₁) (ψ₂ : B₂ →ₗ[k] A₂)
    (s₁ : B₁ →ₗ[k] B₀) (s₂ : B₂ →ₗ[k] B₁) (s₃ : B₃ →ₗ[k] B₂)
    (u : kˣ)
    (hφ₁ : ∀ x, φ₂ (a₁ x) = (u : k) • b₁ (φ₁ x)) (hφ₂ : ∀ x, φ₃ (a₂ x) = (u : k) • b₂ (φ₂ x))
    (hψφ₂ : ∀ x, ψ₂ (φ₂ x) = x) (hφ₃ : Function.Injective φ₃)
    (h₁ : ∀ y, φ₁ (ψ₁ y) = y + b₀ (s₁ y) + s₂ (b₁ y))
    (h₂ : ∀ y, φ₂ (ψ₂ y) = y + b₁ (s₂ y) + s₃ (b₂ y)) :
    Nonempty ((↥(LinearMap.ker a₂) ⧸ (LinearMap.range a₁).submoduleOf (LinearMap.ker a₂)) ≃ₗ[k]
      (↥(LinearMap.ker b₂) ⧸ (LinearMap.range b₁).submoduleOf (LinearMap.ker b₂))) := by
  have hu : ∀ (V : Type) [AddCommGroup V] [Module k V] (v : V), (u : k) • v = 0 → v = 0 := by
    intro V _ _ v hv
    have := congrArg (fun w => ((u⁻¹ : kˣ) : k) • w) hv
    simpa [smul_smul] using this
  have hφ : ∀ x ∈ LinearMap.ker a₂, φ₂ x ∈ LinearMap.ker b₂ := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    have h := hφ₂ x
    rw [hx, map_zero] at h
    exact hu _ _ h.symm
  have hφ₂inj : Function.Injective φ₂ := Function.LeftInverse.injective hψφ₂
  let Φ := Submodule.mapQ ((LinearMap.range a₁).submoduleOf (LinearMap.ker a₂))
    ((LinearMap.range b₁).submoduleOf (LinearMap.ker b₂)) (φ₂.restrict hφ) (by
      rintro ⟨_, _⟩ ⟨y, rfl⟩
      exact ⟨(u : k) • φ₁ y, by rw [map_smul]; exact (hφ₁ y).symm⟩)
  refine ⟨LinearEquiv.ofBijective Φ ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [Submodule.mkQ_apply] at hz ⊢
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨w, hw⟩ := hz
    have hw' : b₁ w = φ₂ x := hw
    refine ⟨((u⁻¹ : kˣ) : k) • ψ₁ w, ?_⟩
    show a₁ (((u⁻¹ : kˣ) : k) • ψ₁ w) = x
    apply hφ₂inj
    have e1 : φ₂ (a₁ (((u⁻¹ : kˣ) : k) • ψ₁ w)) = b₁ w + b₁ (s₂ (b₁ w)) := by
      rw [map_smul, map_smul, hφ₁, smul_smul, Units.inv_mul, one_smul, h₁, map_add, map_add, hb,
        add_zero]
    have e2 : φ₂ x = b₁ w + b₁ (s₂ (b₁ w)) := by
      have h := h₂ (b₁ w)
      rw [hb', map_zero, add_zero, hw', hψφ₂] at h
      rw [hw']
      exact h
    rw [e1, e2]
  · intro z
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [LinearMap.mem_ker] at hy
    have hx : ψ₂ y ∈ LinearMap.ker a₂ := by
      rw [LinearMap.mem_ker]
      apply hφ₃
      rw [hφ₂, h₂, hy, map_zero, add_zero, map_add, hy, hb', add_zero, smul_zero, map_zero]
    refine ⟨Submodule.Quotient.mk ⟨ψ₂ y, hx⟩, ?_⟩
    rw [Submodule.mkQ_apply]
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    refine ⟨s₂ y, ?_⟩
    show b₁ (s₂ y) = φ₂ (ψ₂ y) - y
    rw [h₂, hy, map_zero, add_zero, add_sub_cancel_left]

/-- Maps of three-term sequences in both directions whose composites are homotopic to the
identities induce an isomorphism between the homologies in the middle. -/
theorem kerRange_equiv_of_homotopy {A A' B B' C C' : Type} [AddCommGroup A] [Module k A]
    [AddCommGroup A'] [Module k A'] [AddCommGroup B] [Module k B] [AddCommGroup B'] [Module k B']
    [AddCommGroup C] [Module k C] [AddCommGroup C'] [Module k C']
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (f' : A' →ₗ[k] B') (g' : B' →ₗ[k] C')
    (φA : A →ₗ[k] A') (φB : B →ₗ[k] B') (φC : C →ₗ[k] C')
    (ψA : A' →ₗ[k] A) (ψB : B' →ₗ[k] B) (ψC : C' →ₗ[k] C)
    (hφf : ∀ x, φB (f x) = f' (φA x)) (hφg : ∀ x, φC (g x) = g' (φB x))
    (hψf : ∀ x, ψB (f' x) = f (ψA x)) (hψg : ∀ x, ψC (g' x) = g (ψB x))
    (s : B →ₗ[k] A) (t : C →ₗ[k] B) (s' : B' →ₗ[k] A') (t' : C' →ₗ[k] B')
    (hs : ∀ x, ψB (φB x) - x = f (s x) + t (g x))
    (hs' : ∀ x, φB (ψB x) - x = f' (s' x) + t' (g' x)) :
    Nonempty ((↥(LinearMap.ker g) ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)) ≃ₗ[k]
      (↥(LinearMap.ker g') ⧸ (LinearMap.range f').submoduleOf (LinearMap.ker g'))) := by
  have hφ : ∀ x ∈ LinearMap.ker g, φB x ∈ LinearMap.ker g' := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← hφg, hx, map_zero]
  have hψ : ∀ x ∈ LinearMap.ker g', ψB x ∈ LinearMap.ker g := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← hψg, hx, map_zero]
  refine ⟨LinearEquiv.ofLinearMap
    (Submodule.mapQ _ _ (φB.restrict hφ) (by
      rintro ⟨_, _⟩ ⟨y, rfl⟩
      exact ⟨φA y, (hφf y).symm⟩))
    (Submodule.mapQ _ _ (ψB.restrict hψ) (by
      rintro ⟨_, _⟩ ⟨y, rfl⟩
      exact ⟨ψA y, (hψf y).symm⟩)) ?_ ?_⟩
  · refine LinearMap.ext fun z => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Submodule.mapQ_apply, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨s' x, ?_⟩
    have h := hs' x
    rw [LinearMap.mem_ker.mp hx, map_zero, add_zero] at h
    exact h.symm
  · refine LinearMap.ext fun z => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Submodule.mapQ_apply, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨s x, ?_⟩
    have h := hs x
    rw [LinearMap.mem_ker.mp hx, map_zero, add_zero] at h
    exact h.symm

end ThreeTerm

namespace BimoduleComplex

variable {n m : ℕ}

theorem hochschildDiff_eq (M : BimoduleComplex k n) : M.hochschildDiff = koszulDiff M.theta :=
  rfl

/-- The map induced on the Koszul chains by the differential of the complex. -/
def vert (M : BimoduleComplex k n) :
    (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n) → M.carrier) :=
  M.d.compLeft (Finset (Fin n))

theorem vert_apply (M : BimoduleComplex k n) (f : Finset (Fin n) → M.carrier)
    (I : Finset (Fin n)) : M.vert f I = M.d (f I) :=
  rfl

theorem vert_vert (M : BimoduleComplex k n) (f : Finset (Fin n) → M.carrier) :
    M.vert (M.vert f) = 0 := by
  funext I
  exact M.d_d_apply (f I)

/-- A homogeneous chain map between the Koszul complexes of two complexes of graded bimodules,
possibly over polynomial rings in different numbers of variables: a linear map between the
spaces of Koszul chains that commutes with the Koszul differentials and carries the chains of
degree `(i, p, b)` to chains of degree `(i + i₀, p + p₀, b + b₀)`. -/
structure ChainHom (M : BimoduleComplex k n) (N : BimoduleComplex k m) (i₀ p₀ b₀ : ℤ) where
  /-- The underlying linear map. -/
  toFun : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin m) → N.carrier)
  mem : ∀ (i p b : ℤ) (f : Finset (Fin n) → M.carrier), f ∈ M.koszulChains i p b →
    toFun f ∈ N.koszulChains (i + i₀) (p + p₀) (b + b₀)
  comm : ∀ f, N.hochschildDiff (toFun f) = toFun (M.hochschildDiff f)

namespace ChainHom

variable {M : BimoduleComplex k n} {N : BimoduleComplex k m} {i₀ p₀ b₀ : ℤ}

theorem mem' (Φ : ChainHom M N i₀ p₀ b₀) {i p b i' p' b' : ℤ} (hi : i + i₀ = i')
    (hp : p + p₀ = p') (hb : b + b₀ = b') {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.koszulChains i p b) : Φ.toFun f ∈ N.koszulChains i' p' b' := by
  subst hi hp hb
  exact Φ.mem i p b f hf

theorem mem_cycles (Φ : ChainHom M N i₀ p₀ b₀) {i p b i' p' b' : ℤ} (hi : i + i₀ = i')
    (hp : p + p₀ = p') (hb : b + b₀ = b') {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.hochschildCycles i p b) : Φ.toFun f ∈ N.hochschildCycles i' p' b' := by
  refine Submodule.mem_inf.mpr ⟨Φ.mem' hi hp hb (Submodule.mem_inf.mp hf).1, ?_⟩
  rw [LinearMap.mem_ker, Φ.comm, LinearMap.mem_ker.mp (Submodule.mem_inf.mp hf).2, map_zero]

theorem mem_boundaries (Φ : ChainHom M N i₀ p₀ b₀) {i p b i' p' b' : ℤ} (hi : i + i₀ = i')
    (hp : p + p₀ = p') (hb : b + b₀ = b') {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.hochschildBoundaries i p b) : Φ.toFun f ∈ N.hochschildBoundaries i' p' b' := by
  obtain ⟨g, hg, rfl⟩ := hf
  exact ⟨Φ.toFun g, Φ.mem' (by omega) (by omega) hb hg, Φ.comm g⟩

/-- The map induced on Hochschild homology by a homogeneous chain map. -/
def hom (Φ : ChainHom M N i₀ p₀ b₀) (i p b : ℤ) {i' p' b' : ℤ} (hi : i + i₀ = i')
    (hp : p + p₀ = p') (hb : b + b₀ = b') :
    hochschildHomology M i p b →ₗ[k] hochschildHomology N i' p' b' :=
  Submodule.mapQ ((M.hochschildBoundaries i p b).submoduleOf (M.hochschildCycles i p b))
    ((N.hochschildBoundaries i' p' b').submoduleOf (N.hochschildCycles i' p' b'))
    (Φ.toFun.restrict (fun _ hf => Φ.mem_cycles hi hp hb hf))
    (fun _ hgb => Φ.mem_boundaries hi hp hb hgb)

theorem hom_mk (Φ : ChainHom M N i₀ p₀ b₀) (i p b : ℤ) {i' p' b' : ℤ} (hi : i + i₀ = i')
    (hp : p + p₀ = p') (hb : b + b₀ = b') (x : ↥(M.hochschildCycles i p b)) :
    Φ.hom i p b hi hp hb (hochschildHomology.mk M i p b x) =
      hochschildHomology.mk N i' p' b' ⟨Φ.toFun x, Φ.mem_cycles hi hp hb x.2⟩ :=
  rfl

/-- A homogeneous chain map that commutes, up to a scalar, with the maps induced by the
differentials of the complexes induces maps on Hochschild homology with the same property. -/
theorem hom_hochschildHomologyMap (Φ : ChainHom M N i₀ p₀ b₀) (u : k)
    (hu : ∀ f, Φ.toFun (M.vert f) = u • N.vert (Φ.toFun f)) (i p : ℤ) {b b₁ i' p' b' b₁' : ℤ}
    (hi : i + i₀ = i') (hp : p + p₀ = p') (hb : b + b₀ = b') (hb₁ : b₁ + b₀ = b₁')
    (h1 : b + 1 = b₁) (h1' : b' + 1 = b₁') (z : hochschildHomology M i p b) :
    Φ.hom i p b₁ hi hp hb₁ (hochschildHomologyMap M i p b b₁ h1 z) =
      u • hochschildHomologyMap N i' p' b' b₁' h1' (Φ.hom i p b hi hp hb z) := by
  obtain ⟨x, rfl⟩ := hochschildHomology.mk_surjective M i p b z
  rw [hochschildHomologyMap_mk, hom_mk, hom_mk, hochschildHomologyMap_mk, ← map_smul]
  congr 1
  exact Subtype.ext (hu x)

end ChainHom

theorem hochschildHomologyMap_hochschildHomologyMap (M : BimoduleComplex k n) (i p : ℤ)
    {b b₁ b₂ : ℤ} (h1 : b + 1 = b₁) (h2 : b₁ + 1 = b₂) (z : hochschildHomology M i p b) :
    hochschildHomologyMap M i p b₁ b₂ h2 (hochschildHomologyMap M i p b b₁ h1 z) = 0 := by
  obtain ⟨x, rfl⟩ := hochschildHomology.mk_surjective M i p b z
  rw [hochschildHomologyMap_mk, hochschildHomologyMap_mk]
  have h0 : (⟨M.d.compLeft (Finset (Fin n)) (M.d.compLeft (Finset (Fin n)) x),
      M.compLeft_d_mem_hochschildCycles h2 _ (M.compLeft_d_mem_hochschildCycles h1 x x.2)⟩ :
      ↥(M.hochschildCycles i p b₂)) = 0 :=
    Subtype.ext (M.vert_vert x)
  rw [h0, map_zero]

namespace ChainHom

variable {M : BimoduleComplex k n} {N : BimoduleComplex k m} {i₀ p₀ b₀ j₀ q₀ c₀ : ℤ}

/-- If `Ψ ∘ Φ` is homotopic to the identity by a homogeneous homotopy, then the maps induced on
Hochschild homology compose to the identity. -/
theorem hom_hom_eq (Φ : ChainHom M N i₀ p₀ b₀) (Ψ : ChainHom N M j₀ q₀ c₀)
    (H : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n) → M.carrier))
    (hH : ∀ (i p b : ℤ) (f : Finset (Fin n) → M.carrier), f ∈ M.koszulChains i p b →
      H f ∈ M.koszulChains (i + 1) (p - 2) b)
    (h : ∀ f, Ψ.toFun (Φ.toFun f) - f = M.hochschildDiff (H f) + H (M.hochschildDiff f))
    (i p b : ℤ) {i' p' b' : ℤ} (hi : i + i₀ = i') (hp : p + p₀ = p') (hb : b + b₀ = b')
    (hi' : i' + j₀ = i) (hp' : p' + q₀ = p) (hb' : b' + c₀ = b)
    (z : hochschildHomology M i p b) :
    Ψ.hom i' p' b' hi' hp' hb' (Φ.hom i p b hi hp hb z) = z := by
  obtain ⟨x, rfl⟩ := hochschildHomology.mk_surjective M i p b z
  rw [hom_mk, hom_mk, ← sub_eq_zero, ← map_sub, hochschildHomology.mk_eq_zero_iff]
  show Ψ.toFun (Φ.toFun x) - x ∈ M.hochschildBoundaries i p b
  rw [h, LinearMap.mem_ker.mp (Submodule.mem_inf.mp x.2).2, map_zero, add_zero]
  exact ⟨H x, hH i p b x (Submodule.mem_inf.mp x.2).1, rfl⟩

/-- If `Φ ∘ Ψ` differs from the identity by a homotopy for the Koszul differential and by
`D S + S D`, where `D` is induced by the differential of the complex and `S` is a homogeneous
chain map lowering the homological degree by one, then the maps induced on Hochschild homology
satisfy the same identity. -/
theorem hom_hom_eq_add (Ψ : ChainHom M N i₀ p₀ b₀) (Φ : ChainHom N M j₀ q₀ c₀)
    (S : ChainHom M M 0 0 (-1))
    (H : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n) → M.carrier))
    (hH : ∀ (i p b : ℤ) (f : Finset (Fin n) → M.carrier), f ∈ M.koszulChains i p b →
      H f ∈ M.koszulChains (i + 1) (p - 2) b)
    (h : ∀ f, Φ.toFun (Ψ.toFun f) - f = M.hochschildDiff (H f) + H (M.hochschildDiff f) +
      M.vert (S.toFun f) + S.toFun (M.vert f))
    (i p : ℤ) {bm b b₁ i' p' b' : ℤ} (hi : i + i₀ = i') (hp : p + p₀ = p') (hb : b + b₀ = b')
    (hi' : i' + j₀ = i) (hp' : p' + q₀ = p) (hb' : b' + c₀ = b) (hm : bm + 1 = b)
    (h1 : b + 1 = b₁) (z : hochschildHomology M i p b) :
    Φ.hom i' p' b' hi' hp' hb' (Ψ.hom i p b hi hp hb z) =
      z + hochschildHomologyMap M i p bm b hm
          (S.hom i p b (add_zero i) (add_zero p) (by omega) z) +
        S.hom i p b₁ (add_zero i) (add_zero p) (by omega)
          (hochschildHomologyMap M i p b b₁ h1 z) := by
  obtain ⟨x, rfl⟩ := hochschildHomology.mk_surjective M i p b z
  rw [hom_mk, hom_mk, hochschildHomologyMap_mk, hom_mk, hom_mk, hochschildHomologyMap_mk,
    ← map_add, ← map_add, ← sub_eq_zero, ← map_sub, hochschildHomology.mk_eq_zero_iff]
  show Φ.toFun (Ψ.toFun x) - (x + M.vert (S.toFun x) + S.toFun (M.vert x)) ∈
    M.hochschildBoundaries i p b
  have e : Φ.toFun (Ψ.toFun x) - (x + M.vert (S.toFun x) + S.toFun (M.vert x)) =
      M.hochschildDiff (H x) := by
    have h' := h x
    rw [LinearMap.mem_ker.mp (Submodule.mem_inf.mp x.2).2, map_zero, add_zero] at h'
    rw [sub_eq_iff_eq_add] at h' ⊢
    rw [h']
    abel
  rw [e]
  exact ⟨H x, hH i p b x (Submodule.mem_inf.mp x.2).1, rfl⟩

end ChainHom

section Main

variable {Q : BimoduleComplex k m} {P : BimoduleComplex k n} {i₀ p₀ b₀ j₀ q₀ c₀ : ℤ}

/-- A homogeneous chain map that commutes up to a unit with the maps induced by the
differentials of the complexes and induces bijections on Hochschild homology induces
isomorphisms on triply graded homology. -/
theorem tripleHomology_equiv_of_bijective (Φ : ChainHom Q P i₀ p₀ b₀) (u : kˣ)
    (hΦ : ∀ f, Φ.toFun (Q.vert f) = (u : k) • P.vert (Φ.toFun f))
    (hbij : ∀ (i p b : ℤ) {i' p' b' : ℤ} (hi : i + i₀ = i') (hp : p + p₀ = p') (hb : b + b₀ = b'),
      Function.Bijective (Φ.hom i p b hi hp hb))
    (i p b : ℤ) {i' p' b' : ℤ} (hi : i + i₀ = i') (hp : p + p₀ = p') (hb : b + b₀ = b') :
    Nonempty (tripleHomology Q i p b ≃ₗ[k] tripleHomology P i' p' b') := by
  have hb1 : b - 1 + b₀ = b' - 1 := by omega
  have hb2 : b + 1 + b₀ = b' + 1 := by omega
  refine kerRange_equiv_of_retract
    (hochschildHomologyMap Q i p (b - 1) b (sub_add_cancel b 1))
    (hochschildHomologyMap Q i p b (b + 1) rfl)
    (hochschildHomologyMap P i' p' (b' - 1 - 1) (b' - 1) (sub_add_cancel (b' - 1) 1))
    (hochschildHomologyMap P i' p' (b' - 1) b' (sub_add_cancel b' 1))
    (hochschildHomologyMap P i' p' b' (b' + 1) rfl)
    (fun x => hochschildHomologyMap_hochschildHomologyMap P i' p' _ _ x)
    (fun x => hochschildHomologyMap_hochschildHomologyMap P i' p' _ _ x)
    (Φ.hom i p (b - 1) hi hp hb1) (Φ.hom i p b hi hp hb)
    (Φ.hom i p (b + 1) hi hp hb2)
    (LinearEquiv.ofBijective _ (hbij i p (b - 1) hi hp hb1)).symm.toLinearMap
    (LinearEquiv.ofBijective _ (hbij i p b hi hp hb)).symm.toLinearMap
    0 0 0 u ?_ ?_ ?_ ?_ ?_ ?_
  · intro x
    exact Φ.hom_hochschildHomologyMap u hΦ i p hi hp _ _ _ _ x
  · intro x
    exact Φ.hom_hochschildHomologyMap u hΦ i p hi hp _ _ _ _ x
  · intro x
    exact (LinearEquiv.ofBijective _ (hbij i p b hi hp hb)).symm_apply_apply x
  · exact (hbij i p (b + 1) hi hp hb2).1
  · intro y
    simp only [LinearMap.zero_apply, map_zero, add_zero]
    exact (LinearEquiv.ofBijective _ (hbij i p (b - 1) hi hp hb1)).apply_symm_apply y
  · intro y
    simp only [LinearMap.zero_apply, map_zero, add_zero]
    exact (LinearEquiv.ofBijective _ (hbij i p b hi hp hb)).apply_symm_apply y

/-- A homomorphism of bimodules of homological degree `e` commutes with the Koszul
differentials. -/
theorem hochschildDiff_compLeft {M N : BimoduleComplex k n} {e : ℤ}
    {f : M.carrier →ₗ[k] N.carrier} (hf : M.IsHom N e f) (g : Finset (Fin n) → M.carrier) :
    N.hochschildDiff (f.compLeft (Finset (Fin n)) g) =
      f.compLeft (Finset (Fin n)) (M.hochschildDiff g) := by
  funext J
  simp only [hochschildDiff, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compLeft_apply,
    Function.comp_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have h1 := LinearMap.congr_fun (hf.1 i) (g (insert i J))
  have h2 := LinearMap.congr_fun (hf.2.1 i) (g (insert i J))
  simp only [LinearMap.comp_apply] at h1 h2
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, h1, h2]

/-- The chain map between the Koszul complexes induced by a homomorphism of bimodules of
homological degree `e`. -/
def ChainHom.ofIsHom {M N : BimoduleComplex k n} {e : ℤ} (f : M.carrier →ₗ[k] N.carrier)
    (hf : M.IsHom N e f) : ChainHom M N 0 0 e where
  toFun := f.compLeft (Finset (Fin n))
  mem i p b g hg := by
    rw [add_zero, add_zero]
    rw [mem_koszulChains] at hg ⊢
    intro I
    refine ⟨fun hI => hf.2.2 _ _ _ ((hg I).1 hI), fun hI => ?_⟩
    simp [(hg I).2 hI]
  comm g := hochschildDiff_compLeft hf g

/-- Homotopy equivalent complexes of graded bimodules have isomorphic triply graded homology in
all degrees. -/
theorem tripleHomology_equiv_of_homotopyEquivalent {M N : BimoduleComplex k n}
    (e : M.HomotopyEquivalent N) (i p b : ℤ) :
    Nonempty (tripleHomology M i p b ≃ₗ[k] tripleHomology N i p b) := by
  obtain ⟨f, g, h, h', hf, hfd, hg, hgd, hh, hh', hgf, hfg⟩ := e
  have hF : ∀ x, (ChainHom.ofIsHom f hf).toFun (M.vert x) =
      (1 : k) • N.vert ((ChainHom.ofIsHom f hf).toFun x) := fun x => by
    rw [one_smul]
    funext I
    exact LinearMap.congr_fun hfd (x I)
  have hG : ∀ x, (ChainHom.ofIsHom g hg).toFun (N.vert x) =
      (1 : k) • M.vert ((ChainHom.ofIsHom g hg).toFun x) := fun x => by
    rw [one_smul]
    funext I
    exact LinearMap.congr_fun hgd (x I)
  have h1 : ∀ x, (ChainHom.ofIsHom g hg).toFun ((ChainHom.ofIsHom f hf).toFun x) - x =
      M.hochschildDiff ((0 : (Finset (Fin n) → M.carrier) →ₗ[k] _) x) +
        (0 : (Finset (Fin n) → M.carrier) →ₗ[k] _) (M.hochschildDiff x) +
        M.vert ((ChainHom.ofIsHom h hh).toFun x) + (ChainHom.ofIsHom h hh).toFun (M.vert x) :=
    fun x => by
      rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero, zero_add]
      funext I
      exact LinearMap.congr_fun hgf (x I)
  have h2 : ∀ x, (ChainHom.ofIsHom f hf).toFun ((ChainHom.ofIsHom g hg).toFun x) - x =
      N.hochschildDiff ((0 : (Finset (Fin n) → N.carrier) →ₗ[k] _) x) +
        (0 : (Finset (Fin n) → N.carrier) →ₗ[k] _) (N.hochschildDiff x) +
        N.vert ((ChainHom.ofIsHom h' hh').toFun x) + (ChainHom.ofIsHom h' hh').toFun (N.vert x) :=
    fun x => by
      rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero, zero_add]
      funext I
      exact LinearMap.congr_fun hfg (x I)
  have h0 : ∀ (X : BimoduleComplex k n) (i p b : ℤ) (x : Finset (Fin n) → X.carrier),
      x ∈ X.koszulChains i p b →
        (0 : (Finset (Fin n) → X.carrier) →ₗ[k] _) x ∈ X.koszulChains (i + 1) (p - 2) b :=
    fun X i p b x _ => by
      rw [LinearMap.zero_apply]
      exact zero_mem _
  refine kerRange_equiv_of_homotopy _ _ _ _
    ((ChainHom.ofIsHom f hf).hom i p (b - 1) (add_zero i) (add_zero p) (add_zero _))
    ((ChainHom.ofIsHom f hf).hom i p b (add_zero i) (add_zero p) (add_zero _))
    ((ChainHom.ofIsHom f hf).hom i p (b + 1) (add_zero i) (add_zero p) (add_zero _))
    ((ChainHom.ofIsHom g hg).hom i p (b - 1) (add_zero i) (add_zero p) (add_zero _))
    ((ChainHom.ofIsHom g hg).hom i p b (add_zero i) (add_zero p) (add_zero _))
    ((ChainHom.ofIsHom g hg).hom i p (b + 1) (add_zero i) (add_zero p) (add_zero _))
    (fun z => ?_) (fun z => ?_) (fun z => ?_) (fun z => ?_)
    ((ChainHom.ofIsHom h hh).hom i p b (add_zero i) (add_zero p) (by omega))
    ((ChainHom.ofIsHom h hh).hom i p (b + 1) (add_zero i) (add_zero p) (by omega))
    ((ChainHom.ofIsHom h' hh').hom i p b (add_zero i) (add_zero p) (by omega))
    ((ChainHom.ofIsHom h' hh').hom i p (b + 1) (add_zero i) (add_zero p) (by omega))
    (fun z => ?_) (fun z => ?_)
  · have := (ChainHom.ofIsHom f hf).hom_hochschildHomologyMap 1 hF i p (add_zero i) (add_zero p)
      (add_zero (b - 1)) (add_zero b) (sub_add_cancel b 1) (sub_add_cancel b 1) z
    rwa [one_smul] at this
  · have := (ChainHom.ofIsHom f hf).hom_hochschildHomologyMap 1 hF i p (add_zero i) (add_zero p)
      (add_zero b) (add_zero (b + 1)) rfl rfl z
    rwa [one_smul] at this
  · have := (ChainHom.ofIsHom g hg).hom_hochschildHomologyMap 1 hG i p (add_zero i) (add_zero p)
      (add_zero (b - 1)) (add_zero b) (sub_add_cancel b 1) (sub_add_cancel b 1) z
    rwa [one_smul] at this
  · have := (ChainHom.ofIsHom g hg).hom_hochschildHomologyMap 1 hG i p (add_zero i) (add_zero p)
      (add_zero b) (add_zero (b + 1)) rfl rfl z
    rwa [one_smul] at this
  · rw [(ChainHom.ofIsHom f hf).hom_hom_eq_add (ChainHom.ofIsHom g hg) (ChainHom.ofIsHom h hh) 0
      (h0 M) h1 i p (add_zero i) (add_zero p) (add_zero b) (add_zero i) (add_zero p) (add_zero b)
      (sub_add_cancel b 1) rfl z]
    abel
  · rw [(ChainHom.ofIsHom g hg).hom_hom_eq_add (ChainHom.ofIsHom f hf) (ChainHom.ofIsHom h' hh') 0
      (h0 N) h2 i p (add_zero i) (add_zero p) (add_zero b) (add_zero i) (add_zero p) (add_zero b)
      (sub_add_cancel b 1) rfl z]
    abel

end Main

end BimoduleComplex

end Soergel
