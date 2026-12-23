import Canon.RepresentationTheory.Homological.GroupCohomology.Relative
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.Topology.Instances.ZMod

universe u

open CategoryTheory MonoidalCategory ZeroObject

namespace NT.Witnesses.RepresentationTheory.Homological.GroupCohomology.Relative

section Cup

variable {G : Type} [Group G] [Finite G]

instance : NeZero (Nat.card G : ℚ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩

theorem isZero_succ (M : Rep ℚ G) (n : ℕ) : Limits.IsZero (groupCohomology M (n + 1)) :=
  (isZero_Ext_succ_of_projective (Rep.trivial ℚ G ℚ) M n).of_iso <|
    groupCohomologyIsoExt _ _

theorem subsingleton_of_pos (M : Rep ℚ G) {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (groupCohomology M n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ModuleCat.subsingleton_of_isZero (isZero_succ M m)

omit [Finite G] in
/-- The pairing `Mᴳ × Nᴳ → Pᴳ` induced by `φ : M ⊗ N ⟶ P`. -/
noncomputable def invPair {M N P : Rep ℚ G} (φ : M ⊗ N ⟶ P) :
    M.ρ.invariants →ₗ[ℚ] N.ρ.invariants →ₗ[ℚ] P.ρ.invariants :=
  LinearMap.mk₂ ℚ (fun x y => ⟨φ.hom (x.1 ⊗ₜ[ℚ] y.1), fun g => by
      rw [← Rep.hom_comm_apply]
      congr 1
      change (M.ρ.tprod N.ρ) g (x.1 ⊗ₜ y.1) = _
      rw [Representation.tprod_apply, TensorProduct.map_tmul, x.2 g, y.2 g]⟩)
    (fun _ _ _ => by ext; simp [TensorProduct.add_tmul])
    (fun _ _ _ => by ext; simp [← TensorProduct.smul_tmul', map_smul])
    (fun _ _ _ => by ext; simp [TensorProduct.tmul_add])
    (fun _ _ _ => by ext; simp)

omit [Finite G] in
/-- The degree-`(0,0)` cup product, transported along `H0Iso`. -/
noncomputable def cup₀ {M N P : Rep ℚ G} (φ : M ⊗ N ⟶ P) :
    groupCohomology M 0 →ₗ[ℚ] groupCohomology N 0 →ₗ[ℚ] groupCohomology P 0 :=
  ((invPair φ).compl₁₂ (groupCohomology.H0Iso M).hom.hom
    (groupCohomology.H0Iso N).hom.hom).compr₂ (groupCohomology.H0Iso P).inv.hom

omit [Finite G] in
/-- The cup product family: `cup₀` in degree `(0,0)`, zero otherwise. -/
noncomputable def cupFam {M N P : Rep ℚ G} (φ : M ⊗ N ⟶ P) :
    ∀ r s t : ℕ, r + s = t →
      groupCohomology M r →ₗ[ℚ] groupCohomology N s →ₗ[ℚ] groupCohomology P t
  | 0, 0, 0, _ => cup₀ φ
  | _, _, _, _ => 0

omit [Finite G] in
theorem H0Iso_hom_cup₀ {M N P : Rep ℚ G} (φ : M ⊗ N ⟶ P) (x : groupCohomology M 0)
    (y : groupCohomology N 0) :
    ((groupCohomology.H0Iso P).hom.hom (cup₀ φ x y) : P) =
      φ.hom (((groupCohomology.H0Iso M).hom.hom x : M) ⊗ₜ[ℚ]
        ((groupCohomology.H0Iso N).hom.hom y : N)) := by
  simp [cup₀, invPair]

omit [Finite G] in
theorem H0Iso_hom_map {A B : Rep ℚ G} (f : A ⟶ B) (x : groupCohomology A 0) :
    ((groupCohomology.H0Iso B).hom.hom ((groupCohomology.map (MonoidHom.id G) f 0).hom x) : B) =
      f.hom ((groupCohomology.H0Iso A).hom.hom x : A) := by
  exact congrArg (fun u => (u.hom x : B)) (groupCohomology.map_id_comp_H0Iso_hom (k := ℚ) f)

omit [Finite G] in
theorem cup₀_naturality {M N P M' N' P' : Rep ℚ G} (φ : M ⊗ N ⟶ P) (φ' : M' ⊗ N' ⟶ P')
    (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P') (hφ : φ ≫ h = (f ⊗ₘ g) ≫ φ')
    (x : groupCohomology M 0) (y : groupCohomology N 0) :
    cup₀ φ' ((groupCohomology.map (MonoidHom.id G) f 0).hom x)
        ((groupCohomology.map (MonoidHom.id G) g 0).hom y) =
      (groupCohomology.map (MonoidHom.id G) h 0).hom (cup₀ φ x y) := by
  have hinj : Function.Injective (groupCohomology.H0Iso P').hom.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  apply hinj
  apply Subtype.ext
  rw [H0Iso_hom_cup₀, H0Iso_hom_map, H0Iso_hom_map, H0Iso_hom_map, H0Iso_hom_cup₀]
  have := congrArg (fun u => u.hom (((groupCohomology.H0Iso M).hom.hom x : M) ⊗ₜ[ℚ]
    ((groupCohomology.H0Iso N).hom.hom y : N))) hφ
  exact this.symm

/-- The cup product on `H^*(C₂, -)` with rational coefficients (Milne, *Class field theory*, II §1,
p. 74, display (18), for `G = C₂`, `k = ℚ`). -/
noncomputable def cupC₂ : groupCohomology.CupProduct ℚ (Multiplicative (ZMod 2)) where
  cup φ r s t h := cupFam φ r s t h
  cup_naturality {M N P M' N' P'} φ φ' f g h hφ r s t hrs x y := by
    by_cases ht : t = 0
    · obtain ⟨rfl, rfl, rfl⟩ : r = 0 ∧ s = 0 ∧ t = 0 := by omega
      exact cup₀_naturality φ φ' f g h hφ x y
    · exact (subsingleton_of_pos P' ht).elim _ _
  cup_zero φ x y := H0Iso_hom_cup₀ φ x y
  cup_δ_left {S T} hS hT N φ₁ φ₂ φ₃ _ _ r s t h x y :=
    (subsingleton_of_pos T.X₁ (Nat.succ_ne_zero t)).elim _ _
  cup_δ_right {S T} hS hT M φ₁ φ₂ φ₃ _ _ r s t h x y :=
    (subsingleton_of_pos T.X₁ (Nat.succ_ne_zero t)).elim _ _

end Cup

section RelExt

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G) [H.Normal] (M : Rep.{u} k G)

/-- The carrier of `Hom_H(M, N)`. -/
noncomputable abbrev HomH (N : Rep.{u} k G) := (Rep.smoothLinHom H M N).toSubmodule

variable {H M}

theorem homH_ext {N : Rep.{u} k G} {w w' : HomH H M N} (h : ∀ m, w.1.1 m = w'.1.1 m) :
    w = w' :=
  Subtype.ext (Subtype.ext (LinearMap.ext h))

/-- Postcomposition `Hom_H(M, N) → Hom_H(M, N')` with a `G`-map `f : N ⟶ N'`. -/
noncomputable def postLin {N N' : Rep.{u} k G} (f : N ⟶ N') : HomH H M N →ₗ[k] HomH H M N' where
  toFun w := ⟨⟨f.hom.toLinearMap ∘ₗ w.1.1, fun h => LinearMap.ext fun m => by
      have := congrArg f.hom (LinearMap.congr_fun (w.1.2 h) m)
      simpa [Representation.linHom_apply, Rep.hom_comm_apply] using this⟩, by
    obtain ⟨U, hU⟩ := w.2
    refine ⟨U, fun g hg => LinearMap.ext fun m => ?_⟩
    have := congrArg (fun u : M →ₗ[k] N => f.hom (u m)) (hU g hg)
    simpa [Representation.linHom_apply, Rep.hom_comm_apply] using this⟩
  map_add' _ _ := homH_ext fun _ => by simp
  map_smul' _ _ := homH_ext fun _ => by simp

@[simp] theorem postLin_apply {N N' : Rep.{u} k G} (f : N ⟶ N') (w : HomH H M N) (m : M) :
    (postLin f w).1.1 m = f.hom (w.1.1 m) := rfl

variable (H M)

/-- The family `Ext⁰ = Hom_H(M, -)`, `Extʳ⁺¹ = 0`. -/
noncomputable def extFam : ℕ → DiscreteRep k G ⥤ Rep.{u} k (G ⧸ H)
  | 0 => Rep.smoothLinHomFunctor H M
  | _ + 1 => (Functor.const _).obj 0

theorem isZero_extFam_succ (r : ℕ) (N : DiscreteRep k G) :
    Limits.IsZero ((extFam H M (r + 1)).obj N) :=
  Limits.isZero_zero _

instance (r : ℕ) (N : DiscreteRep k G) : Subsingleton ((extFam H M (r + 1)).obj N) :=
  (Rep.isZero_iff (M := (extFam H M (r + 1)).obj N)).1 (isZero_extFam_succ H M r N)

end RelExt

section RelExtModel

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G) [H.Normal] (M : Rep ℚ G)

/-- Relative `Ext_H^*(M, -)` for a finite group over `ℚ`: every short exact sequence of
`ℚ[G]`-modules splits, so `Hom_H(M, -)` is exact and the higher relative Ext groups vanish. -/
noncomputable def relExtOfFinite : Rep.RelExt H M where
  ext := extFam H M
  iso₀ := Iso.refl _
  isZero_of_injective r I _ := isZero_extFam_succ H M r I
  δ _ _ _ _ _ := 0
  δ_naturality _ _ _ _ _ _ h₁' _ _ r := (isZero_extFam_succ H M r ⟨_, h₁'⟩).eq_of_tgt _ _
  mono₀ {S} hS h₁ h₂ x hx := by
    have hinj := (Rep.mono_iff_injective S.f).1 hS.mono_f
    refine homH_ext fun m => hinj ?_
    have : S.f.hom (x.1.1 m) = 0 := congrArg (fun w : HomH H M S.X₂ => w.1.1 m) hx
    show S.f.hom (x.1.1 m) = S.f.hom 0
    rw [this, map_zero]
  exact₂ {S} hS h₁ h₂ h₃ r y := by
    cases r with
    | zero =>
      let sp := hS.splittingOfInjective
      constructor
      · intro hy
        refine ⟨postLin sp.r y, homH_ext fun m => ?_⟩
        have h1 : S.f.hom (sp.r.hom (y.1.1 m)) + sp.s.hom (S.g.hom (y.1.1 m)) = y.1.1 m :=
          congrArg (fun φ => φ.hom (y.1.1 m)) sp.id
        have h2 : S.g.hom (y.1.1 m) = 0 := congrArg (fun w : HomH H M S.X₃ => w.1.1 m) hy
        rw [h2, map_zero, add_zero] at h1
        exact h1
      · rintro ⟨x, rfl⟩
        refine homH_ext fun m => ?_
        have : S.g.hom (S.f.hom (x.1.1 m)) = 0 := congrArg (fun φ => φ.hom (x.1.1 m)) S.zero
        exact this
    | succ r => exact iff_of_true (Subsingleton.elim _ _) ⟨0, Subsingleton.elim _ _⟩
  exact₃ {S} hS h₁ h₂ h₃ r y := by
    refine iff_of_true (Subsingleton.elim _ _) ?_
    cases r with
    | zero =>
      let sp := hS.splittingOfInjective
      refine ⟨postLin sp.s y, homH_ext fun m => ?_⟩
      have : S.g.hom (sp.s.hom (y.1.1 m)) = y.1.1 m := congrArg (fun φ => φ.hom (y.1.1 m)) sp.s_g
      exact this
    | succ r => exact ⟨0, Subsingleton.elim _ _⟩
  exact₁ hS h₁ h₂ h₃ r y := iff_of_true (Subsingleton.elim _ _) ⟨0, Subsingleton.elim _ _⟩

end RelExtModel

/-- The subgroup `H = 2ℤ/4ℤ` of `G = ℤ/4ℤ` (written multiplicatively), of order two. -/
def twoZMod4 : Subgroup (Multiplicative (ZMod 4)) := Subgroup.zpowers (Multiplicative.ofAdd 2)

/-- Relative `Ext_H^r(ℚ, N)` for `H = 2ℤ/4ℤ ⊂ G = ℤ/4ℤ` with discrete topology and rational
coefficients: `Ext⁰_H(ℚ, N) = Hom_H(ℚ, N) ≅ N^H` as a `G/H`-module, `Extʳ_H = 0` for `r ≥ 1`
(Milne, *Arithmetic duality theorems*, §0, p. 5). -/
noncomputable def relExtZMod4 :
    Rep.RelExt twoZMod4 (Rep.trivial ℚ (Multiplicative (ZMod 4)) ℚ) :=
  relExtOfFinite _ _

end NT.Witnesses.RepresentationTheory.Homological.GroupCohomology.Relative
