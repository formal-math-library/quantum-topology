import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.ChartPairing
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.DeRham.ChartExtension

/-!
# Horizontal sections of the dual bundle are the dual of the top de Rham cohomology

Let two affine charts cover the product, meeting where their coordinates are inverse units, with a
residue on the differentials of the overlap.  For a perfect invariant form, a horizontal section
of the bundle of `V'` gives the functional "residue of the pairing" on the one-forms on the overlap
with values in the bundle of `V`; it kills the forms of the charts and the derivatives, and every
functional that does so comes from exactly one horizontal section.

## Main results

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.residue_pairingMap_eq_zero`.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.eq_zero_of_residue_pairingMap`.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.exists_horizontal_of_functional`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct KaehlerDifferential
open ClassicalLanglands hiding associatedBundle

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} (M : Y.Modules)

/-- Restricting a section twice is restricting it once. -/
theorem map_map_of_le {W W' W'' : Y.Opens} (h : W ≤ W') (h' : W' ≤ W'') (s : Γ(M, W'')) :
    M.presheaf.map (homOfLE h).op (M.presheaf.map (homOfLE h').op s) =
      M.presheaf.map (homOfLE (h.trans h')).op s :=
  (ConcreteCategory.congr_hom (M.presheaf.map_comp (homOfLE h').op (homOfLE h).op) s).symm

/-- Sections on two opens covering the space that agree on their intersection glue. -/
theorem exists_glue_of_cover {U₀ U₁ : Y.Opens} (hcover : ∀ y : Y, y ∈ U₀ ∨ y ∈ U₁)
    (a : Γ(M, U₀)) (b : Γ(M, U₁))
    (hab : M.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op a =
      M.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op b) :
    ∃ s : Γ(M, ⊤), M.presheaf.map (homOfLE (le_top : U₀ ≤ ⊤)).op s = a ∧
      M.presheaf.map (homOfLE (le_top : U₁ ≤ ⊤)).op s = b := by
  let F : TopCat.Sheaf Ab.{u} Y.toTopCat := ⟨M.presheaf, M.isSheaf⟩
  let V : Bool → Y.Opens := fun i => cond i U₀ U₁
  let sf : ∀ i, Γ(M, V i) := fun i => match i with
    | true => a
    | false => b
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' V ⊤ (fun i => homOfLE le_top)
    (fun y _ => (hcover y).elim (fun h => Opens.mem_iSup.2 ⟨true, h⟩)
      fun h => Opens.mem_iSup.2 ⟨false, h⟩) sf (by
      rintro (_ | _) (_ | _)
      · rfl
      · have h' := congrArg (M.presheaf.map (homOfLE (inf_comm (V false) (V true)).le).op) hab
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← Functor.map_comp] at h'
        exact h'.symm
      · exact hab
      · rfl)
  exact ⟨s, hs true, hs false⟩

/-- On a quasi-coherent module a high power of the function carries a section on its basic open
to the affine open. -/
theorem exists_forall_pow_smul_mem [M.IsQuasicoherent] {W W' : Y.Opens} (hW : IsAffineOpen W)
    (f : Γ(Y, W)) (h : W' ≤ W) (hW' : W' = Y.basicOpen f) (m : Γ(M, W')) :
    ∃ n : ℕ, ∀ i, n ≤ i → ∃ x : Γ(M, W),
      M.presheaf.map (homOfLE h).op x = Y.presheaf.map (homOfLE h).op f ^ i • m := by
  subst hW'
  obtain ⟨n, x, hx⟩ := (isLocalizingOn_of_isAffineOpen (M := M) hW).exists_lift f m
  refine ⟨n, fun i hi => ⟨f ^ (i - n) • x, ?_⟩⟩
  refine (M.map_smul (homOfLE h) (f ^ (i - n)) x).trans ?_
  refine (congrArg (_ • ·) hx).trans ?_
  rw [map_pow, smul_smul, ← pow_add, Nat.sub_add_cancel hi]

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

open SatakeTheory.RankOne
open DeRhamPairing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  (c : P.ConnectionAlongFst) {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
  {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A) {U₀ U₁ : (X ⊗ S).left.Opens}
  [Algebra A Γ((X ⊗ S).left, U₀)] [Algebra A Γ((X ⊗ S).left, U₁)]
  [Algebra A Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  [Algebra Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  [Algebra Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  [IsScalarTower A Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  [IsScalarTower A Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁)]
  (hres₀ : ∀ a, algebraMap Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₀ ⊓ U₁) a =
    (X ⊗ S).left.presheaf.map (homOfLE inf_le_left).op a)
  (hres₁ : ∀ a, algebraMap Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁) a =
    (X ⊗ S).left.presheaf.map (homOfLE inf_le_right).op a)
  {θ₀ : Ω[Γ((X ⊗ S).left, U₀)⁄A] →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ U₀)}
  {θ₁ : Ω[Γ((X ⊗ S).left, U₁)⁄A] →+ Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ U₁)}
  {θ : Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A] →+
    Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ (U₀ ⊓ U₁))}
  (hθ₀ : IsFormsMap θ₀) (hθ₁ : IsFormsMap θ₁) (hθ : IsFormsMap θ)
  {v : Γ((X ⊗ S).left, U₀ ⊓ U₁)ˣ} {ρ : Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A] →ₗ[A] A}
  (hρ : IsResidue (IsScalarTower.toAlgHom A Γ((X ⊗ S).left, U₀) Γ((X ⊗ S).left, U₀ ⊓ U₁)).range
    (IsScalarTower.toAlgHom A Γ((X ⊗ S).left, U₁) Γ((X ⊗ S).left, U₀ ⊓ U₁)).range
    (LinearMap.range ((KaehlerDifferential.map A A Γ((X ⊗ S).left, U₀)
      Γ((X ⊗ S).left, U₀ ⊓ U₁)).restrictScalars A))
    (LinearMap.range ((KaehlerDifferential.map A A Γ((X ⊗ S).left, U₁)
      Γ((X ⊗ S).left, U₀ ⊓ U₁)).restrictScalars A))
    v (KaehlerDifferential.D A Γ((X ⊗ S).left, U₀ ⊓ U₁)) ρ)

include hρ hθ hres₀ hres₁ hθ₀ hθ₁ in
/-- **A horizontal section gives a functional killing the charts and the derivatives.** -/
theorem residue_pairingMap_eq_zero {s : Γ(P.associatedBundle V', ⊤)}
    (hs : c.derivativeApp sA V' ⊤ s = 0)
    {ψ : Γ(formsModule P V, U₀ ⊓ U₁) →ₗ[Γ((X ⊗ S).left, U₀ ⊓ U₁)]
      Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A]}
    (hψ : ∀ m, θ (ψ m) = formPairing B hB _
      ((P.associatedBundle V').presheaf.map (homOfLE le_top).op s) m) :
    (∀ m, ρ (ψ ((formsModule P V).presheaf.map (homOfLE inf_le_left).op m)) = 0) ∧
      (∀ m, ρ (ψ ((formsModule P V).presheaf.map (homOfLE inf_le_right).op m)) = 0) ∧
      ∀ e, ρ (ψ (c.derivativeApp sA V (U₀ ⊓ U₁) e)) = 0 := by
  refine ⟨fun m => ?_, fun m => ?_, fun e => ?_⟩
  · obtain ⟨ψ₀, hψ₀⟩ := hθ₀.exists_pairingMap B hB
      ((P.associatedBundle V').presheaf.map (homOfLE (le_top : U₀ ≤ ⊤)).op s)
    rw [← one_smul Γ((X ⊗ S).left, U₀ ⊓ U₁) (ψ _)]
    refine (hρ.perp₀ _).2 ⟨ψ₀ m, ?_⟩ 1 (one_mem _)
    exact (hθ₀.pairingMap_map B hB inf_le_left hres₀ hθ hψ₀
      (fun x => (hψ x).trans (by rw [Scheme.Modules.map_map_of_le])) m).symm
  · obtain ⟨ψ₁, hψ₁⟩ := hθ₁.exists_pairingMap B hB
      ((P.associatedBundle V').presheaf.map (homOfLE (le_top : U₁ ≤ ⊤)).op s)
    rw [← one_smul Γ((X ⊗ S).left, U₀ ⊓ U₁) (ψ _)]
    refine (hρ.perp₁ _).2 ⟨ψ₁ m, ?_⟩ 1 (one_mem _)
    exact (hθ₁.pairingMap_map B hB inf_le_right hres₁ hθ hψ₁
      (fun x => (hψ x).trans (by rw [Scheme.Modules.map_map_of_le])) m).symm
  · have hs' : c.derivativeApp sA V' (U₀ ⊓ U₁)
        ((P.associatedBundle V').presheaf.map (homOfLE le_top).op s) = 0 := by
      rw [c.derivativeApp_map sA, hs, map_zero]
    have : ψ (c.derivativeApp sA V (U₀ ⊓ U₁) e) = D A Γ((X ⊗ S).left, U₀ ⊓ U₁)
        (P.bundlePairing B hB _ ((P.associatedBundle V').presheaf.map (homOfLE le_top).op s) e) :=
      hθ.injective (by rw [hψ, c.formPairing_derivative B hB sA hs', hθ.D_eq])
    rw [this, hρ.exact]

variable (hperf : Function.Bijective B) (hgood : HasFormFrames P V)
  (hU₀ : IsAffineOpen U₀) (hU₁ : IsAffineOpen U₁) (hcover : ∀ y, y ∈ U₀ ∨ y ∈ U₁)
  (hinj₀ : Function.Injective (KaehlerDifferential.map A A Γ((X ⊗ S).left, U₀)
    Γ((X ⊗ S).left, U₀ ⊓ U₁)))
  (hinj₁ : Function.Injective (KaehlerDifferential.map A A Γ((X ⊗ S).left, U₁)
    Γ((X ⊗ S).left, U₀ ⊓ U₁)))

omit c in
include hρ hθ hres₀ hres₁ hθ₀ hθ₁ hperf hgood hU₀ hU₁ hcover hinj₀ hinj₁ in
/-- **A section giving the zero functional is zero.** -/
theorem eq_zero_of_residue_pairingMap {s : Γ(P.associatedBundle V', ⊤)}
    {ψ : Γ(formsModule P V, U₀ ⊓ U₁) →ₗ[Γ((X ⊗ S).left, U₀ ⊓ U₁)]
      Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A]}
    (hψ : ∀ m, θ (ψ m) = formPairing B hB _
      ((P.associatedBundle V').presheaf.map (homOfLE le_top).op s) m)
    (h0 : ∀ m, ρ (ψ m) = 0) : s = 0 := by
  have hψ0 : ∀ m, ψ m = 0 := fun m => hρ.nondegenerate _ fun a => by rw [← map_smul]; exact h0 _
  refine TopCat.Sheaf.eq_of_locally_eq₂
    (⟨(P.associatedBundle V').presheaf, (P.associatedBundle V').isSheaf⟩ :
      TopCat.Sheaf Ab.{u} (X ⊗ S).left.toTopCat)
    (homOfLE (le_top : U₀ ≤ ⊤)) (homOfLE (le_top : U₁ ≤ ⊤)) (fun y _ => hcover y) s 0 ?_ ?_
  · refine Eq.trans ?_ (map_zero _).symm
    refine hθ₀.eq_zero_of_pairingMap_eq_zero B hB inf_le_left hres₀ hθ hperf hgood hU₀ hinj₀
      (ψ' := ψ) (fun m => (hψ m).trans ?_) hψ0
    exact congrArg (fun u => formPairing B hB _ u m)
      ((P.associatedBundle V').map_map_of_le _ _ s).symm
  · refine Eq.trans ?_ (map_zero _).symm
    refine hθ₁.eq_zero_of_pairingMap_eq_zero B hB inf_le_right hres₁ hθ hperf hgood hU₁ hinj₁
      (ψ' := ψ) (fun m => (hψ m).trans ?_) hψ0
    exact congrArg (fun u => formPairing B hB _ u m)
      ((P.associatedBundle V').map_map_of_le _ _ s).symm

variable [Module A Γ(formsModule P V, U₀ ⊓ U₁)]
  [IsScalarTower A Γ((X ⊗ S).left, U₀ ⊓ U₁) Γ(formsModule P V, U₀ ⊓ U₁)]
  (t₀ : Γ((X ⊗ S).left, U₀)) (t₁ : Γ((X ⊗ S).left, U₁))
  (ht₀ : U₀ ⊓ U₁ = (X ⊗ S).left.basicOpen t₀) (ht₁ : U₀ ⊓ U₁ = (X ⊗ S).left.basicOpen t₁)
  (hv₀ : (v : Γ((X ⊗ S).left, U₀ ⊓ U₁)) =
    (X ⊗ S).left.presheaf.map (homOfLE inf_le_left).op t₀)
  (hv₁ : ((v⁻¹ : Γ((X ⊗ S).left, U₀ ⊓ U₁)ˣ) : Γ((X ⊗ S).left, U₀ ⊓ U₁)) =
    (X ⊗ S).left.presheaf.map (homOfLE inf_le_right).op t₁)

omit c in
include hρ hθ hθ₀ hθ₁ hres₀ hres₁ hperf hgood hU₀ hU₁ hinj₀ hinj₁ ht₀ ht₁ hv₀ hv₁ hcover in
/-- A functional killing the forms of the charts is the residue of the pairing with a section. -/
theorem exists_section_of_functional (μ : Γ(formsModule P V, U₀ ⊓ U₁) →ₗ[A] A)
    (h₀ : ∀ m, μ ((formsModule P V).presheaf.map (homOfLE inf_le_left).op m) = 0)
    (h₁ : ∀ m, μ ((formsModule P V).presheaf.map (homOfLE inf_le_right).op m) = 0) :
    ∃ (s : Γ(P.associatedBundle V', ⊤))
      (ψ : Γ(formsModule P V, U₀ ⊓ U₁) →ₗ[Γ((X ⊗ S).left, U₀ ⊓ U₁)]
        Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A]),
      (∀ m, θ (ψ m) = formPairing B hB _
        ((P.associatedBundle V').presheaf.map (homOfLE le_top).op s) m) ∧
      ∀ m, μ m = ρ (ψ m) := by
  have := isQuasicoherent_formsModule B hB hgood
  let M₀ := Submodule.span A (Set.range fun m : Γ(formsModule P V, U₀) =>
    (formsModule P V).presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op m)
  let M₁ := Submodule.span A (Set.range fun m : Γ(formsModule P V, U₁) =>
    (formsModule P V).presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op m)
  have hloc₀ : ∀ m : Γ(formsModule P V, U₀ ⊓ U₁), ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ i →
      ((v ^ i : Γ((X ⊗ S).left, U₀ ⊓ U₁)ˣ) : Γ((X ⊗ S).left, U₀ ⊓ U₁)) • m ∈ M₀ := fun m => by
    obtain ⟨N, hN⟩ := (formsModule P V).exists_forall_pow_smul_mem hU₀ t₀ inf_le_left ht₀ m
    refine ⟨N, fun i hi => ?_⟩
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg N).trans hi)
    obtain ⟨x, hx⟩ := hN j (by exact_mod_cast hi)
    rw [zpow_natCast, Units.val_pow_eq_pow_val, hv₀, ← hx]
    exact Submodule.subset_span ⟨x, rfl⟩
  have hloc₁ : ∀ m : Γ(formsModule P V, U₀ ⊓ U₁), ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ i →
      ((v ^ (-i) : Γ((X ⊗ S).left, U₀ ⊓ U₁)ˣ) : Γ((X ⊗ S).left, U₀ ⊓ U₁)) • m ∈ M₁ := fun m => by
    obtain ⟨N, hN⟩ := (formsModule P V).exists_forall_pow_smul_mem hU₁ t₁ inf_le_right ht₁ m
    refine ⟨N, fun i hi => ?_⟩
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg N).trans hi)
    obtain ⟨x, hx⟩ := hN j (by exact_mod_cast hi)
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hv₁, ← hx]
    exact Submodule.subset_span ⟨x, rfl⟩
  obtain ⟨ψ, hψ, -⟩ := existsUnique_linearMap hρ hloc₀ hloc₁ μ
    (fun m hm => (Submodule.span_le.2 (Set.range_subset_iff.2 h₀) : M₀ ≤ LinearMap.ker μ) hm)
    (fun m hm => (Submodule.span_le.2 (Set.range_subset_iff.2 h₁) : M₁ ≤ LinearMap.ker μ) hm)
  obtain ⟨s', hs'⟩ := exists_formPairing_eq B hB hperf hgood (ht₀ ▸ hU₀.basicOpen t₀)
    (θ.comp ψ.toAddMonoidHom)
    (fun a m => (congrArg θ (ψ.map_smul a m)).trans (hθ.smul_eq _ _)) fun m => hθ.appLE_diag _
  obtain ⟨s₀, hs₀⟩ := hθ₀.exists_section_extension B hB inf_le_left hres₀ hθ hperf hgood hU₀
    hinj₀ t₀ ht₀ s' (ψ' := ψ) (fun m => (hs' m).symm) fun m => (hρ.perp₀ _).1 (by
      rintro _ ⟨b, rfl⟩
      rw [← map_smul, ← hψ]
      refine (congrArg μ ?_).trans (h₀ (b • m))
      exact ((congrArg (· • _) (hres₀ b)).trans
        ((formsModule P V).map_smul (homOfLE inf_le_left) b m).symm))
  obtain ⟨s₁, hs₁⟩ := hθ₁.exists_section_extension B hB inf_le_right hres₁ hθ hperf hgood hU₁
    hinj₁ t₁ ht₁ s' (ψ' := ψ) (fun m => (hs' m).symm) fun m => (hρ.perp₁ _).1 (by
      rintro _ ⟨b, rfl⟩
      rw [← map_smul, ← hψ]
      refine (congrArg μ ?_).trans (h₁ (b • m))
      exact ((congrArg (· • _) (hres₁ b)).trans
        ((formsModule P V).map_smul (homOfLE inf_le_right) b m).symm))
  obtain ⟨s, hs, -⟩ := (P.associatedBundle V').exists_glue_of_cover hcover s₀ s₁
    (hs₀.trans hs₁.symm)
  refine ⟨s, ψ, fun m => (hs' m).symm.trans (congrArg (fun u => formPairing B hB _ u m) ?_), hψ⟩
  rw [← hs₀, ← hs, ← CategoryTheory.comp_apply, ← Functor.map_comp]
  rfl

include hρ hθ hθ₀ hθ₁ hres₀ hres₁ hperf hgood hU₀ hU₁ hinj₀ hinj₁ ht₀ ht₁ hv₀ hv₁ hcover in
/-- **A functional killing the charts and the derivatives is the residue of the pairing with a
horizontal section.** -/
theorem exists_horizontal_of_functional (μ : Γ(formsModule P V, U₀ ⊓ U₁) →ₗ[A] A)
    (h₀ : ∀ m, μ ((formsModule P V).presheaf.map (homOfLE inf_le_left).op m) = 0)
    (h₁ : ∀ m, μ ((formsModule P V).presheaf.map (homOfLE inf_le_right).op m) = 0)
    (hD : ∀ e, μ (c.derivativeApp sA V (U₀ ⊓ U₁) e) = 0) :
    ∃ (s : Γ(P.associatedBundle V', ⊤))
      (ψ : Γ(formsModule P V, U₀ ⊓ U₁) →ₗ[Γ((X ⊗ S).left, U₀ ⊓ U₁)]
        Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A]),
      c.derivativeApp sA V' ⊤ s = 0 ∧
      (∀ m, θ (ψ m) = formPairing B hB _
        ((P.associatedBundle V').presheaf.map (homOfLE le_top).op s) m) ∧
      ∀ m, μ m = ρ (ψ m) := by
  obtain ⟨s, ψ, hs, hψ⟩ := exists_section_of_functional B hB hres₀ hres₁ hθ₀ hθ₁ hθ hρ hperf
    hgood hU₀ hU₁ hcover hinj₀ hinj₁ t₀ t₁ ht₀ ht₁ hv₀ hv₁ μ h₀ h₁
  have h01 : c.derivativeApp sA V' (U₀ ⊓ U₁)
      ((P.associatedBundle V').presheaf.map (homOfLE le_top).op s) = 0 := by
    refine c.derivativeApp_eq_zero_of_formPairing B hB sA hperf (ht₀ ▸ hU₀.basicOpen t₀)
      fun e => ?_
    set σ := P.bundlePairing B hB (U₀ ⊓ U₁)
      ((P.associatedBundle V').presheaf.map (homOfLE le_top).op s)
    let Φ : Γ(P.associatedBundle V, U₀ ⊓ U₁) →+ Ω[Γ((X ⊗ S).left, U₀ ⊓ U₁)⁄A] :=
      ψ.toAddMonoidHom.comp (c.derivativeApp sA V (U₀ ⊓ U₁))
    have hΦ : ∀ a e, Φ (a • e) = a • Φ e + σ e • D A Γ((X ⊗ S).left, U₀ ⊓ U₁) a := fun a e =>
      hθ.pairingMap_derivativeApp_smul c B hB sA hs a e
    rw [← hs, ← hθ.D_eq]
    exact congrArg θ (DeRhamPairing.eq_D_of_residue_eq_zero hρ σ Φ hΦ
      (fun e => (hψ _).symm.trans (hD e)) e)
  refine ⟨s, ψ, ?_, hs, hψ⟩
  refine TopCat.Sheaf.eq_of_locally_eq₂
    (⟨(formsModule P V').presheaf, (formsModule P V').isSheaf⟩ :
      TopCat.Sheaf Ab.{u} (X ⊗ S).left.toTopCat)
    (homOfLE (le_top : U₀ ≤ ⊤)) (homOfLE (le_top : U₁ ≤ ⊤)) (fun y _ => hcover y) _ 0 ?_ ?_
  · refine ((c.derivativeApp_map sA le_top s).symm.trans ?_).trans (map_zero _).symm
    refine hθ₀.derivativeApp_eq_zero_of_res c B hB inf_le_left hres₀ sA hθ hperf hU₀ hinj₀
      (Eq.trans (congrArg _ ?_) h01)
    exact (P.associatedBundle V').map_map_of_le _ _ s
  · refine ((c.derivativeApp_map sA le_top s).symm.trans ?_).trans (map_zero _).symm
    refine hθ₁.derivativeApp_eq_zero_of_res c B hB inf_le_right hres₁ sA hθ hperf hU₁ hinj₁
      (Eq.trans (congrArg _ ?_) h01)
    exact (P.associatedBundle V').map_map_of_le _ _ s

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

end
