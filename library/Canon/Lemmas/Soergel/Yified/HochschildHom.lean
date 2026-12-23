import Canon.Lemmas.Soergel.HochschildOperators

/-!
# Hochschild cohomology as a functor of maps of bimodules

A linear map between two complexes of graded bimodules that commutes with both actions of the
variables induces a linear map between their Hochschild cohomologies.

## Main definitions

* `Soergel.BimoduleComplex.biHom M N`: the maps that commute with both actions.
* `Soergel.BimoduleComplex.hochschildHom`: the induced map on Hochschild cohomology.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The linear maps that commute with both actions of the variables. -/
def biHom (M N : BimoduleComplex k n) : Submodule k (M.carrier →ₗ[k] N.carrier) where
  carrier := {f | (∀ i m, f (M.xl i m) = N.xl i (f m)) ∧ ∀ i m, f (M.xr i m) = N.xr i (f m)}
  add_mem' hf hg := ⟨fun i m => by simp [hf.1, hg.1], fun i m => by simp [hf.2, hg.2]⟩
  zero_mem' := ⟨fun i m => by simp, fun i m => by simp⟩
  smul_mem' c f hf := ⟨fun i m => by simp [hf.1], fun i m => by simp [hf.2]⟩

theorem mem_biHom {M N : BimoduleComplex k n} {f : M.carrier →ₗ[k] N.carrier} :
    f ∈ biHom M N ↔
      (∀ i m, f (M.xl i m) = N.xl i (f m)) ∧ ∀ i m, f (M.xr i m) = N.xr i (f m) :=
  Iff.rfl

theorem IsBimodHom.mem_biHom {M N : BimoduleComplex k n} {a b : ℤ}
    {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N a b f) : f ∈ biHom M N :=
  ⟨hf.xl, hf.xr⟩

theorem biHom_comp {M N P : BimoduleComplex k n} {f : M.carrier →ₗ[k] N.carrier}
    {g : N.carrier →ₗ[k] P.carrier} (hg : g ∈ biHom N P) (hf : f ∈ biHom M N) :
    g ∘ₗ f ∈ biHom M P :=
  ⟨fun i m => by simp [hf.1, hg.1], fun i m => by simp [hf.2, hg.2]⟩

theorem mem_biHom_of_mem_biCentralizer {M : BimoduleComplex k n} {f : Module.End k M.carrier}
    (hf : f ∈ M.biCentralizer) : f ∈ biHom M M :=
  ⟨fun i m => LinearMap.congr_fun (mem_leftCentralizer.mp hf.1 i).eq m,
    fun i m => LinearMap.congr_fun (mem_rightCentralizer.mp hf.2 i).eq m⟩

theorem mem_biCentralizer_of_mem_biHom {M : BimoduleComplex k n} {f : Module.End k M.carrier}
    (hf : f ∈ biHom M M) : f ∈ M.biCentralizer :=
  ⟨mem_leftCentralizer.mpr fun i => LinearMap.ext fun m => hf.1 i m,
    mem_rightCentralizer.mpr fun i => LinearMap.ext fun m => hf.2 i m⟩

theorem biHom_theta {M N : BimoduleComplex k n} {f : M.carrier →ₗ[k] N.carrier}
    (hf : f ∈ biHom M N) (i : Fin n) (m : M.carrier) : f (M.theta i m) = N.theta i (f m) := by
  simp [theta, hf.1, hf.2]

variable {M N P : BimoduleComplex k n} (S : Finset (Fin n))

/-- A linear map acting on every component of a cochain. -/
def componentwiseHom (M N : BimoduleComplex k n) :
    (M.carrier →ₗ[k] N.carrier) →ₗ[k] (M.KoszulCochains S →ₗ[k] N.KoszulCochains S) where
  toFun f := LinearMap.compLeft f _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem componentwiseHom_apply (f : M.carrier →ₗ[k] N.carrier) (φ : M.KoszulCochains S)
    (I : {I : Finset (Fin n) // I ⊆ S}) : componentwiseHom S M N f φ I = f (φ I) :=
  rfl

theorem componentwiseHom_exteriorMul (f : M.carrier →ₗ[k] N.carrier) (i : Fin n)
    (φ : M.KoszulCochains S) :
    componentwiseHom S M N f (M.exteriorMul S i φ) =
      N.exteriorMul S i (componentwiseHom S M N f φ) := by
  funext I
  rw [componentwiseHom_apply, exteriorMul_apply, exteriorMul_apply]
  split
  · rw [map_zsmul]
    rfl
  · exact map_zero f

theorem componentwiseHom_koszulOn {f : M.carrier →ₗ[k] N.carrier} (hf : f ∈ biHom M N)
    (φ : M.KoszulCochains S) :
    componentwiseHom S M N f (M.koszulOn S φ) = N.koszulOn S (componentwiseHom S M N f φ) := by
  simp only [koszulOn, LinearMap.sum_apply, map_sum, Module.End.mul_apply]
  refine Finset.sum_congr rfl fun i _ => funext fun I => ?_
  rw [componentwiseHom_apply, componentwise_apply, componentwise_apply, biHom_theta hf,
    ← componentwiseHom_exteriorMul, componentwiseHom_apply]

/-- The map induced on Hochschild cohomology by a map that commutes with both actions. -/
def hochschildHom (M N : BimoduleComplex k n) :
    biHom M N →ₗ[k] (M.HochschildTotal S →ₗ[k] N.HochschildTotal S) where
  toFun f := Submodule.mapQ _ _
    ((componentwiseHom S M N (f : M.carrier →ₗ[k] N.carrier)).restrict fun φ hφ => by
      rw [LinearMap.mem_ker] at hφ ⊢
      rw [← componentwiseHom_koszulOn S f.2, hφ, map_zero])
    (by
      rintro ⟨_, _⟩ ⟨ψ, rfl⟩
      exact ⟨componentwiseHom S M N f.1 ψ, (componentwiseHom_koszulOn S f.2 ψ).symm⟩)
  map_add' f g := Submodule.linearMap_qext _ (LinearMap.ext fun v => rfl)
  map_smul' c f := Submodule.linearMap_qext _ (LinearMap.ext fun v => rfl)

theorem hochschildHom_mk (f : biHom M N) (v : ↥(LinearMap.ker (M.koszulOn S))) :
    hochschildHom S M N f (Submodule.Quotient.mk v) = Submodule.Quotient.mk
      ⟨componentwiseHom S M N (f : M.carrier →ₗ[k] N.carrier) v.1, by
        rw [LinearMap.mem_ker, ← componentwiseHom_koszulOn S f.2, LinearMap.mem_ker.mp v.2,
          map_zero]⟩ :=
  rfl

theorem hochschildHom_comp (g : biHom N P) (f : biHom M N) :
    hochschildHom S M P ⟨g.1 ∘ₗ f.1, biHom_comp g.2 f.2⟩ =
      hochschildHom S N P g ∘ₗ hochschildHom S M N f :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

theorem hochschildHom_eq_hochschildEnd (f : M.biCentralizer) :
    hochschildHom S M M ⟨f.1, mem_biHom_of_mem_biCentralizer f.2⟩ = M.hochschildEnd S f :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

theorem hochschildHom_id :
    hochschildHom S M M ⟨LinearMap.id, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩ = LinearMap.id :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

theorem hochschildHom_hochschildWedge (f : biHom M N) (i : Fin n) :
    hochschildHom S M N f ∘ₗ M.hochschildWedge S i =
      N.hochschildWedge S i ∘ₗ hochschildHom S M N f :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
    (Subtype.ext (componentwiseHom_exteriorMul S f.1 i v.1)))

/-- A homogeneous map carries the cochains of one tridegree to cochains of the shifted one. -/
theorem componentwiseHom_mem_koszulPiece {f : M.carrier →ₗ[k] N.carrier} {p q : ℤ}
    (hf : IsBimodHom M N p q f) {a j b : ℤ} {φ : M.KoszulCochains S}
    (hφ : φ ∈ M.koszulPiece S a j b) :
    componentwiseHom S M N f φ ∈ N.koszulPiece S (a + p) j (b + q) := by
  rw [mem_koszulPiece] at hφ ⊢
  intro I
  refine ⟨?_, fun hI => ?_⟩
  · rw [componentwiseHom_apply, add_right_comm]
    exact hf.mem _ _ _ (hφ I).1
  · rw [componentwiseHom_apply, (hφ I).2 hI, map_zero]

theorem hochschildHom_mem_hochschildPiece {f : M.carrier →ₗ[k] N.carrier} {p q : ℤ}
    (hf : IsBimodHom M N p q f) {a j b : ℤ} {z : M.HochschildTotal S}
    (hz : z ∈ M.hochschildPiece S a j b) :
    hochschildHom S M N ⟨f, hf.mem_biHom⟩ z ∈ N.hochschildPiece S (a + p) j (b + q) := by
  obtain ⟨v, hv, rfl⟩ := hz
  refine ⟨⟨componentwiseHom S M N f v.1, ?_⟩, componentwiseHom_mem_koszulPiece S hf hv,
    (hochschildHom_mk S ⟨f, hf.mem_biHom⟩ v).symm⟩
  rw [LinearMap.mem_ker, ← componentwiseHom_koszulOn S hf.mem_biHom, LinearMap.mem_ker.mp v.2,
    map_zero]

end BimoduleComplex

end Soergel
