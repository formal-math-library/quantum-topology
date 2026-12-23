import Canon.AlgebraicGeometry.GIT.Stability
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass

/-!
# The non-vanishing set of a section of a line bundle

On an open set with a generator `e` a section is `f e`, and it has no zero where `f` has none.

## Main results

* `StatementNotions.mem_nonvanishingLocus_iff`: the local description.
* `StatementNotions.nonvanishingLocus_map_iso`, `StatementNotions.nonvanishingLocus_tmul`,
  `StatementNotions.nonvanishingLocus_powSection`: isomorphisms, products and powers.
* `StatementNotions.exists_nonvanishingLocus_eq_basicOpen`: sections on affine schemes.
* `StatementNotions.exists_basicOpen_eq_inf`: the product with a section of the dual.
-/

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Scheme.Modules

namespace StatementNotions

variable {X : Scheme.{u}} {M N : X.Modules}

/-- Where a section is `f` times a generator, it has no zero exactly where `f` has none. -/
theorem mem_nonvanishingLocus_iff {U : X.Opens} {e : Γ(M, U)} (he : IsGenerator M e)
    {s : Γ(M, ⊤)} {f : Γ(X, U)} (hs : M.res le_top s = f • e) {x : X} (hx : x ∈ U) :
    x ∈ nonvanishingLocus M s ↔ x ∈ X.basicOpen f := by
  have hres {V : X.Opens} (h : V ≤ U) : M.res (le_top : V ≤ ⊤) s =
      X.presheaf.map (homOfLE h).op f • M.res h e := by
    rw [← res_smul, ← hs, res_res]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨V, hV, hxV⟩ := Opens.mem_sSup.1 h
    obtain ⟨a, ha⟩ := hV (V ⊓ U) inf_le_left (M.res inf_le_right e)
    have h2 : a * X.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op f = 1 := by
      refine (he _ inf_le_right).1 ?_
      change (a * _) • M.res inf_le_right e = (1 : Γ(X, V ⊓ U)) • M.res inf_le_right e
      rw [mul_smul, ← hres, one_smul]
      exact ha.symm
    have h3 := (X.basicOpen_of_isUnit (IsUnit.of_mul_eq_one_right a h2)).ge
      (show x ∈ V ⊓ U from ⟨hxV, hx⟩)
    rw [Scheme.basicOpen_res] at h3
    exact h3.2
  · refine Opens.mem_sSup.2 ⟨X.basicOpen f, fun W hW t => ?_, h⟩
    have hWU := hW.trans (X.basicOpen_le f)
    obtain ⟨g, rfl⟩ := (he W hWU).2 t
    have hu : IsUnit (X.presheaf.map (homOfLE hWU).op f) := by
      rw [← show resRing hW (resRing (X.basicOpen_le f) f) = _ from
        resRing_resRing (X.basicOpen_le f) hW f]
      exact (X.toRingedSpace.isUnit_res_basicOpen f).map (resRing hW)
    obtain ⟨u, hu⟩ := hu
    refine ⟨g * ↑u⁻¹, ?_⟩
    change g • M.res hWU e = _ • M.res (le_top : W ≤ ⊤) s
    rw [hres hWU, smul_smul, mul_assoc, ← hu, Units.inv_mul, mul_one]

/-- A section of the structure sheaf has no zero where the function has none. -/
theorem nonvanishingLocus_structureModule (f : Γ(X, ⊤)) :
    nonvanishingLocus (structureModule X) f = X.basicOpen f := by
  ext x
  refine mem_nonvanishingLocus_iff (isGenerator_one ⊤) (f := f) ?_ trivial
  refine Eq.trans ?_ (mul_one f).symm
  exact ConcreteCategory.congr_hom (X.presheaf.map_id _) f

/-- An isomorphism carries a section to one with the same zeros. -/
theorem nonvanishingLocus_map_iso (φ : M ≅ N) (s : Γ(M, ⊤)) :
    nonvanishingLocus N (φ.hom.app ⊤ s) = nonvanishingLocus M s := by
  have key {M N : X.Modules} (φ : M ≅ N) (s : Γ(M, ⊤)) :
      nonvanishingLocus M s ≤ nonvanishingLocus N (φ.hom.app ⊤ s) := by
    refine sSup_le_sSup fun V hV W hW t => ?_
    obtain ⟨a, ha⟩ := hV W hW (φ.inv.app W t)
    refine ⟨a, ?_⟩
    have h1 : φ.hom.app W (φ.inv.app W t) = t := congr(($(φ.inv_hom_id)).app W t)
    rw [← h1, ha, Hom.app_smul]
    exact congrArg (a • ·)
      (ConcreteCategory.congr_hom (φ.hom.mapPresheaf.naturality (homOfLE le_top).op) s)
  refine le_antisymm ?_ (key φ s)
  have := key φ.symm (φ.hom.app ⊤ s)
  rwa [show φ.symm.hom.app ⊤ (φ.hom.app ⊤ s) = s from congr(($(φ.hom_inv_id)).app ⊤ s)] at this

/-- A product of sections has no zero exactly where neither factor has one. -/
theorem nonvanishingLocus_tmul (hM : M.IsInvertible) (hN : N.IsInvertible) (s : Γ(M, ⊤))
    (t : Γ(N, ⊤)) :
    nonvanishingLocus (tensorObj M N) (tmul s t) =
      nonvanishingLocus M s ⊓ nonvanishingLocus N t := by
  ext x
  obtain ⟨U, hx, e, he⟩ := hM.exists_isGenerator x
  obtain ⟨V, hxV, e', he'⟩ := hN.exists_isGenerator x
  replace he := he.res (inf_le_left : U ⊓ V ≤ U)
  replace he' := he'.res (inf_le_right : U ⊓ V ≤ V)
  have hxW : x ∈ U ⊓ V := ⟨hx, hxV⟩
  obtain ⟨f, hf⟩ := (he _ le_rfl).2 (M.res le_top s)
  obtain ⟨g, hg⟩ := (he' _ le_rfl).2 (N.res le_top t)
  replace hf : M.res le_top s = f • M.res inf_le_left e := hf.symm.trans (by rw [res_res])
  replace hg : N.res le_top t = g • N.res inf_le_right e' := hg.symm.trans (by rw [res_res])
  have hfg : (tensorObj M N).res le_top (tmul s t) = (f * g) •
      tmul (M.res inf_le_left e) (N.res inf_le_right e') := by
    refine (res_tmul le_top s t).trans ((congrArg₂ tmul hf hg).trans ?_)
    rw [smul_tmul_left, tmul_smul_right, smul_smul]
  show x ∈ nonvanishingLocus _ _ ↔ x ∈ nonvanishingLocus _ _ ∧ x ∈ nonvanishingLocus _ _
  rw [mem_nonvanishingLocus_iff (he.tmul he') hfg hxW, mem_nonvanishingLocus_iff he hf hxW,
    mem_nonvanishingLocus_iff he' hg hxW, Scheme.basicOpen_mul]
  rfl

/-- The class of a power is the power of the class. -/
theorem exists_mk_tensorPower_eq (hM : M.IsInvertible) : ∀ n,
    ∃ h : (tensorPower M n).IsInvertible, Scheme.LineClass.mk _ h = Scheme.LineClass.mk M hM ^ n
  | 0 => ⟨isInvertible_unit X, (pow_zero _).symm⟩
  | n + 1 => by
    obtain ⟨h, hn⟩ := exists_mk_tensorPower_eq hM n
    exact ⟨h.tensorObj hM, by rw [pow_succ, ← hn]; rfl⟩

/-- The powers of a line bundle are line bundles. -/
theorem isInvertible_tensorPower (hM : M.IsInvertible) (n : ℕ) : (tensorPower M n).IsInvertible :=
  (exists_mk_tensorPower_eq hM n).1

/-- A power of a power is a power. -/
theorem nonempty_tensorPower_tensorPower (hM : M.IsInvertible) (k n : ℕ) :
    Nonempty (tensorPower (tensorPower M k) n ≅ tensorPower M (k * n)) := by
  obtain ⟨h, hk⟩ := exists_mk_tensorPower_eq hM k
  obtain ⟨h', hn⟩ := exists_mk_tensorPower_eq h n
  obtain ⟨h'', hkn⟩ := exists_mk_tensorPower_eq hM (k * n)
  exact Scheme.LineClass.mk_eq_mk_iff.1 (hn.trans (by rw [hk, hkn, pow_mul]) : _ = _)

/-- Isomorphic line bundles have isomorphic powers. -/
theorem nonempty_tensorPower_iso (hM : M.IsInvertible) (e : M ≅ N) (n : ℕ) :
    Nonempty (tensorPower M n ≅ tensorPower N n) := by
  obtain ⟨h, hn⟩ := exists_mk_tensorPower_eq hM n
  obtain ⟨h', hn'⟩ := exists_mk_tensorPower_eq (hM.of_iso e) n
  refine Scheme.LineClass.mk_eq_mk_iff.1 (hn.trans (Eq.trans ?_ hn'.symm))
  exact congrArg (· ^ n) (Scheme.LineClass.mk_eq_mk_iff.2 ⟨e⟩)

/-- A positive power of a section has the zeros of the section. -/
theorem nonvanishingLocus_powSection (hM : M.IsInvertible) (s : Γ(M, ⊤)) : ∀ n,
    nonvanishingLocus _ (powSection s (n + 1)) = nonvanishingLocus M s
  | 0 => by
    refine (nonvanishingLocus_tmul (isInvertible_unit X) hM _ s).trans ?_
    refine (congrArg (· ⊓ _) (nonvanishingLocus_structureModule (1 : Γ(X, ⊤)))).trans ?_
    rw [X.basicOpen_of_isUnit isUnit_one, top_inf_eq]
  | n + 1 => by
    refine (nonvanishingLocus_tmul (isInvertible_tensorPower hM (n + 1)) hM _ s).trans ?_
    rw [nonvanishingLocus_powSection hM s n, inf_idem]

/-- On an affine scheme, every point with a line bundle has a section of it without zeros exactly on
some principal open set around the point. -/
theorem exists_nonvanishingLocus_eq_basicOpen [IsAffine X] (hM : M.IsInvertible) (x : X) :
    ∃ (s : Γ(M, ⊤)) (f : Γ(X, ⊤)), x ∈ X.basicOpen f ∧ nonvanishingLocus M s = X.basicOpen f := by
  obtain ⟨U, hx, e, he⟩ := hM.exists_isGenerator x
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hfU⟩ :=
    (isBasis_basicOpen X).exists_subset_of_mem_open hx U.2
  have := hM.isQuasicoherent
  obtain ⟨n, t, ht⟩ := (isLocalizingOn_of_isAffineOpen (M := M) (isAffineOpen_top X)).exists_lift f
    (M.res hfU e)
  refine ⟨f • t, f, hxf, ?_⟩
  ext y
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨V, hyV, e', he'⟩ := hM.exists_isGenerator y
    obtain ⟨g, hg⟩ := (he' _ le_rfl).2 (M.res le_top t)
    have h1 : M.res le_top (f • t) = (X.presheaf.map (homOfLE le_top).op f * g) • e' := by
      rw [res_smul, ← hg, smul_smul, res_self]
    have h2 := (mem_nonvanishingLocus_iff he' h1 hyV).1 hy
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_res] at h2
    exact h2.1.2
  · have h1 : M.res le_top (f • t) =
        X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ (n + 1) • M.res hfU e := by
      rw [res_smul, ht, smul_smul, ← pow_succ']
    refine (mem_nonvanishingLocus_iff (he.res hfU) h1 hy).2 ?_
    rw [X.basicOpen_pow _ n.succ_pos, Scheme.basicOpen_res]
    exact ⟨hy, hy⟩

/-- The product of sections of a power of a line bundle and of the same power of its dual is a
function, without zeros where neither section has one. -/
theorem exists_basicOpen_eq_inf (hM : M.IsInvertible) {n : ℕ} (s : Γ(tensorPower M n, ⊤))
    (t : Γ(tensorPower (dual M) n, ⊤)) :
    ∃ f : Γ(X, ⊤), X.basicOpen f = nonvanishingLocus _ s ⊓ nonvanishingLocus _ t := by
  obtain ⟨h, hn⟩ := exists_mk_tensorPower_eq hM n
  obtain ⟨h', hn'⟩ := exists_mk_tensorPower_eq hM.dual n
  have hone : Scheme.LineClass.mk _ (h.tensorObj h') = 1 := by
    rw [← Scheme.LineClass.mk_mul_mk h h', hn, hn', ← mul_pow, Scheme.LineClass.mk_mul_mk_dual,
      one_pow]
  obtain ⟨e⟩ := Scheme.LineClass.mk_eq_one_iff.1 hone
  exact ⟨e.hom.app ⊤ (tmul s t), (nonvanishingLocus_structureModule _).symm.trans
    ((nonvanishingLocus_map_iso e (tmul s t)).trans (nonvanishingLocus_tmul h h' s t))⟩

end StatementNotions
