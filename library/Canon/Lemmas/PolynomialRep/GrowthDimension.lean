/-
Maps of representation rings that preserve simple classes preserve dimensions.
-/
import Canon.Lemmas.PolynomialRep.AbelianCategory
import Canon.Lemmas.PolynomialRep.CoefficientSpace
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Dimensions and maps of representation rings

Over an algebraically closed field, let two matrix monoids be given, with the Grothendieck rings
of their polynomial representations, and a ring homomorphism between these rings that sends
classes of simple objects to classes of simple objects.  If the class of a simple `V` goes to
the class of a simple `W` then `dim V ≤ dim W`
(`FDRep.IsPolynomial.finrank_le_of_map_eq`): the sum of the squares of the multiplicities of
the simple constituents of the `i`-th tensor power is at least `(dim V) ^ (2 * i)` divided by a
polynomial in `i`, by Burnside's theorem, and at most `(dim W) ^ (2 * i)`.  So an automorphism
of the ring with its simple classes preserves dimensions
(`FDRep.IsPolynomial.finrank_eq_of_ringEquiv`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Filter Topology

universe u v

/-- A sequence of powers bounded by a polynomial multiple of a second one has the smaller
base. -/
theorem Nat.le_of_pow_le_pow_mul_polynomial {a b m : ℕ} (hb : 0 < b)
    (h : ∀ i : ℕ, a ^ i ≤ b ^ i * (i + 1) ^ m) : a ≤ b := by
  by_contra hab
  push Not at hab
  have hr : (1 : ℝ) < (a : ℝ) / b := by
    rw [one_lt_div (Nat.cast_pos.2 hb)]; exact_mod_cast hab
  have ht : Tendsto (fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ m / ((a : ℝ) / b) ^ (i + 1)) atTop
      (𝓝 0) :=
    (tendsto_pow_const_div_const_pow_of_one_lt m hr).comp (tendsto_add_atTop_nat 1)
  obtain ⟨i, hi⟩ := (ht.eventually
    (gt_mem_nhds (inv_pos.2 (zero_lt_one.trans hr)))).exists
  have h' : ((a : ℝ) / b) ^ i ≤ ((i + 1 : ℕ) : ℝ) ^ m := by
    rw [div_pow, div_le_iff₀ (pow_pos (Nat.cast_pos.2 hb) _), mul_comm]
    exact_mod_cast h i
  have hpos : (0 : ℝ) < (a : ℝ) / b := zero_lt_one.trans hr
  rw [div_lt_iff₀ (pow_pos hpos _), pow_succ, mul_comm ((_ : ℝ) ^ i), ← mul_assoc,
    inv_mul_cancel₀ hpos.ne', one_mul] at hi
  exact absurd h' (not_le.2 hi)

namespace FDRep

variable {k : Type u} [Field k] {G : Type v} [Monoid G]

/-- A representation is zero exactly when its space has dimension zero. -/
theorem isZero_iff_finrank_eq_zero {V : FDRep k G} :
    IsZero V ↔ Module.finrank k V = 0 := by
  constructor
  · intro h
    have hid : 𝟙 V = 0 := h.eq_of_src _ _
    have : Subsingleton V := ⟨fun x y => by
      have hx := congrArg (fun f : V ⟶ V => f.hom.hom.hom x) hid
      have hy := congrArg (fun f : V ⟶ V => f.hom.hom.hom y) hid
      exact hx.trans hy.symm⟩
    exact Module.finrank_zero_of_subsingleton
  · intro h
    have : Subsingleton V := Module.finrank_zero_iff.1 h
    exact (IsZero.iff_id_eq_zero V).2 (by ext x; exact Subsingleton.elim _ _)

/-- The coefficients of the image of a morphism that is mono are coefficients of its target. -/
theorem coefficients_le_of_mono {V W : FDRep k G} (f : V ⟶ W) [Mono f] :
    Representation.coefficients V.ρ ≤ Representation.coefficients W.ρ :=
  Representation.coefficients_le_of_injective W.ρ V.ρ f.hom.hom.hom (hom_injective_of_mono f)
    (fun g v => PolynomialRep.fdRep_hom_apply_ρ f g v)

/-- The coefficients of the target of an epimorphism are coefficients of its source. -/
theorem coefficients_le_of_epi {V W : FDRep k G} (f : V ⟶ W) [Epi f] :
    Representation.coefficients W.ρ ≤ Representation.coefficients V.ρ :=
  Representation.coefficients_le_of_surjective V.ρ W.ρ f.hom.hom.hom (hom_surjective_of_epi f)
    (fun g v => PolynomialRep.fdRep_hom_apply_ρ f g v)

/-- If an element of the monoid algebra is nilpotent on the two ends of a short exact sequence
of representations it is nilpotent on the middle term. -/
theorem asAlgebraHom_pow_add_eq_zero {S : ShortComplex (FDRep k G)} (hS : S.ShortExact)
    (r : MonoidAlgebra k G) {m₁ m₂ : ℕ}
    (h₁ : Representation.asAlgebraHom S.X₁.ρ r ^ m₁ = 0)
    (h₂ : Representation.asAlgebraHom S.X₃.ρ r ^ m₂ = 0) :
    Representation.asAlgebraHom S.X₂.ρ r ^ (m₁ + m₂) = 0 := by
  obtain ⟨hf, hg, hker⟩ := shortExact_linear hS
  rw [← map_pow] at h₁ h₂ ⊢
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, hw⟩ : Representation.asAlgebraHom S.X₂.ρ (r ^ m₂) v ∈
      LinearMap.range S.f.hom.hom.hom := by
    rw [← hker, LinearMap.mem_ker, hom_asAlgebraHom_apply, h₂]
    rfl
  rw [pow_add, map_mul, Module.End.mul_apply, ← hw, ← hom_asAlgebraHom_apply, h₁]
  exact map_zero _

namespace IsPolynomial

variable [Infinite k] {n : Type} [Fintype n] [DecidableEq n] {ι : G →* Matrix n n k}

/-- A polynomial representation on a space of dimension zero is a zero object. -/
theorem isZero_of_finrank_eq_zero {V : (IsPolynomial ι).FullSubcategory}
    (h : Module.finrank k V.obj = 0) : IsZero V :=
  (IsZero.iff_id_eq_zero V).2
    (ObjectProperty.hom_ext _ ((isZero_iff_finrank_eq_zero.2 h).eq_of_src _ _))

/-- The class of a polynomial representation is the sum of the classes of simple ones whose
coefficients are among its coefficients, and an element of the monoid algebra that kills all of
them is nilpotent on it. -/
theorem exists_simple_list (V : (IsPolynomial ι).FullSubcategory) :
    ∃ l : List (IsPolynomial ι).FullSubcategory,
      (∀ W ∈ l, Simple W ∧
        Representation.coefficients W.obj.ρ ≤ Representation.coefficients V.obj.ρ) ∧
      GrothendieckRing.mk V = (l.map GrothendieckRing.mk).sum ∧
      ∀ r : MonoidAlgebra k G, (∀ W ∈ l, Representation.asAlgebraHom W.obj.ρ r = 0) →
        IsNilpotent (Representation.asAlgebraHom V.obj.ρ r) := by
  suffices H : ∀ (d : ℕ) (V : (IsPolynomial ι).FullSubcategory),
      Module.finrank k V.obj = d → ∃ l : List (IsPolynomial ι).FullSubcategory,
      (∀ W ∈ l, Simple W ∧
        Representation.coefficients W.obj.ρ ≤ Representation.coefficients V.obj.ρ) ∧
      GrothendieckRing.mk V = (l.map GrothendieckRing.mk).sum ∧
      ∀ r : MonoidAlgebra k G, (∀ W ∈ l, Representation.asAlgebraHom W.obj.ρ r = 0) →
        IsNilpotent (Representation.asAlgebraHom V.obj.ρ r) from H _ V rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro V hd
    by_cases hz : IsZero V
    · have hS : (ShortComplex.mk (0 : V ⟶ V) (0 : V ⟶ V) (by simp)).ShortExact :=
        { exact := ShortComplex.exact_of_isZero_X₂ _ hz
          mono_f := ⟨fun _ _ _ => hz.eq_of_tgt _ _⟩
          epi_g := ⟨fun _ _ _ => hz.eq_of_src _ _⟩ }
      refine ⟨[], by simp, by simpa using GrothendieckRing.mk_shortExact hS, fun r _ => ⟨1, ?_⟩⟩
      have : Subsingleton V.obj := Module.finrank_zero_iff.1
        (isZero_iff_finrank_eq_zero.1 ((IsPolynomial ι).ι.map_isZero hz))
      exact LinearMap.ext fun _ => Subsingleton.elim _ _
    by_cases hs : Simple V
    · exact ⟨[V], by simp [hs], by simp,
        fun r hr => ⟨1, by rw [pow_one]; exact hr V (List.mem_singleton_self V)⟩⟩
    obtain ⟨W, f, hf, hne⟩ : ∃ (W : (IsPolynomial ι).FullSubcategory) (f : W ⟶ V),
        Mono f ∧ ¬(IsIso f ↔ f ≠ 0) := by
      by_contra h
      push Not at h
      exact hs ⟨fun {Y} f _ => h Y f inferInstance⟩
    have hi : ¬IsIso f ∧ f ≠ 0 := by
      by_cases h0 : f = 0
      · refine absurd ⟨fun hI => absurd ?_ hz, fun hn => absurd h0 hn⟩ hne
        exact (IsZero.iff_id_eq_zero V).2 (by subst h0; rw [← IsIso.inv_hom_id (0 : W ⟶ V), comp_zero])
      · exact ⟨fun hI => hne ⟨fun _ => h0, fun _ => hI⟩, h0⟩
    let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)
        mono_f := hf
        epi_g := inferInstance }
    have hadd := finrank_eq_add ι hS
    have hQ : Module.finrank k S.X₃.obj ≠ 0 := by
      intro h
      have : IsZero S.X₃ := isZero_of_finrank_eq_zero h
      have := Abelian.epi_of_cokernel_π_eq_zero f (this.eq_of_tgt _ _)
      exact hi.1 (isIso_of_mono_of_epi f)
    have hW : Module.finrank k W.obj ≠ 0 := by
      intro h
      have : IsZero W := isZero_of_finrank_eq_zero h
      exact hi.2 (this.eq_of_src _ _)
    change Module.finrank k V.obj = Module.finrank k W.obj + _ at hadd
    obtain ⟨l₁, hl₁, hc₁, hn₁⟩ := ih (Module.finrank k W.obj) (by omega) W rfl
    obtain ⟨l₂, hl₂, hc₂, hn₂⟩ := ih (Module.finrank k S.X₃.obj) (by omega) S.X₃ rfl
    have : (IsPolynomial ι).ι.PreservesHomology :=
      { preservesKernels := fun {X Y} f => (IsPolynomial ι).preservesKernels_ι f
        preservesCokernels := fun {X Y} f => (IsPolynomial ι).preservesCokernels_ι f }
    have := (IsPolynomial ι).preservesMonomorphisms_ι_of_isNormalEpiCategory
    have := (IsPolynomial ι).preservesEpimorphisms_ι_of_isNormalMonoCategory
    have : Mono f.hom := (IsPolynomial ι).ι.map_mono f
    have : Epi (cokernel.π f).hom := (IsPolynomial ι).ι.map_epi (cokernel.π f)
    refine ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
    · intro U hU
      rcases List.mem_append.1 hU with hU | hU
      · exact ⟨(hl₁ U hU).1, (hl₁ U hU).2.trans (coefficients_le_of_mono f.hom)⟩
      · exact ⟨(hl₂ U hU).1, (hl₂ U hU).2.trans (coefficients_le_of_epi (cokernel.π f).hom)⟩
    · rw [List.map_append, List.sum_append, ← hc₁, ← hc₂]
      exact GrothendieckRing.mk_shortExact hS
    · intro r hr
      obtain ⟨m₁, hm₁⟩ := hn₁ r fun U hU => hr U (List.mem_append_left _ hU)
      obtain ⟨m₂, hm₂⟩ := hn₂ r fun U hU => hr U (List.mem_append_right _ hU)
      exact ⟨m₁ + m₂, asAlgebraHom_pow_add_eq_zero (hS.map (IsPolynomial ι).ι) r hm₁ hm₂⟩

/-- A simple polynomial representation is simple among all representations. -/
theorem simple_obj (V : (IsPolynomial ι).FullSubcategory) [Simple V] : Simple V.obj := by
  constructor
  intro Y f _
  let Y' : (IsPolynomial ι).FullSubcategory := ⟨Y, (IsPolynomial ι).prop_of_mono f V.property⟩
  let f' : Y' ⟶ V := ObjectProperty.homMk f
  have : Mono f' := ⟨fun a b h =>
    ObjectProperty.hom_ext _ ((cancel_mono f).1 (congrArg (·.hom) h))⟩
  have h := Simple.mono_isIso_iff_nonzero f'
  have h0 : f' = 0 ↔ f = 0 :=
    ⟨fun h => congrArg (·.hom) h, fun h => ObjectProperty.hom_ext _ h⟩
  constructor
  · intro hI
    have : IsIso f' := by
      have : IsIso ((IsPolynomial ι).ι.map f') := hI
      exact isIso_of_reflects_iso f' (IsPolynomial ι).ι
    exact fun hf => h.1 this (h0.2 hf)
  · intro hf
    have := h.2 fun hf' => hf (h0.1 hf')
    exact inferInstanceAs (IsIso ((IsPolynomial ι).ι.map f'))

end IsPolynomial

/-- The representation underlying a simple object is irreducible. -/
theorem isIrreducible_of_simple (V : FDRep k G) [Simple V] :
    Representation.IsIrreducible V.ρ where
  exists_pair_ne := ⟨⊥, ⊤, fun h => by
    have hz : Module.finrank k V = 0 := by
      rw [← finrank_top k V]
      have := congrArg Subrepresentation.toSubmodule h
      exact (congrArg (fun S : Submodule k V => Module.finrank k S) this).symm.trans
        (finrank_bot k V)
    exact Simple.not_isZero V (isZero_iff_finrank_eq_zero.2 hz)⟩
  eq_bot_or_eq_top U := by
    obtain ⟨F, hF⟩ := PolynomialRep.exists_fdRep_hom (V := FDRep.of U.toRepresentation) (W := V)
      U.toSubmodule.subtype (fun g v => rfl)
    have : Mono F := (Action.forget (FGModuleCat k) G ⋙
      forget₂ (FGModuleCat k) (ModuleCat k)).mono_of_mono_map
        ((ModuleCat.mono_iff_injective _).2 (by
          change Function.Injective F.hom.hom.hom
          rw [hF]
          exact Subtype.val_injective))
    by_cases h0 : F = 0
    · left
      apply Subrepresentation.toSubmodule_injective
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      have h := LinearMap.congr_fun hF ⟨x, hx⟩
      rw [h0] at h
      exact h.symm
    · right
      apply Subrepresentation.toSubmodule_injective
      have := (Simple.mono_isIso_iff_nonzero F).2 h0
      have hsurj := hom_surjective_of_epi F
      refine Submodule.eq_top_iff'.2 fun x => ?_
      obtain ⟨y, rfl⟩ := hsurj x
      rw [hF]
      exact y.2

namespace IsPolynomial

variable [IsAlgClosed k] [Infinite k] {n : Type} [Fintype n] [DecidableEq n]
  {ι : G →* Matrix n n k}

/-- Simple polynomial representations with different classes have the squares of their
dimensions bounded by a space containing their coefficients. -/
theorem sum_finrank_sq_le {T : Type*} [Fintype T] (W : T → (IsPolynomial ι).FullSubcategory)
    (hs : ∀ t, Simple (W t)) (hW : Function.Injective fun t => GrothendieckRing.mk (W t))
    (S : Submodule k (G → k)) [FiniteDimensional k S]
    (hS : ∀ t, Representation.coefficients (W t).obj.ρ ≤ S) :
    ∑ t, Module.finrank k (W t).obj ^ 2 ≤ Module.finrank k S := by
  have hso : ∀ t, Simple (W t).obj := fun t => simple_obj (W t)
  refine Representation.sum_finrank_sq_le (fun t => (W t).obj.ρ)
    (fun t => isIrreducible_of_simple _) ?_ S hS
  intro s t f hf hst
  obtain ⟨F, hF⟩ := PolynomialRep.exists_fdRep_hom f hf
  by_cases h0 : F = 0
  · rw [← hF, h0]; rfl
  · have := isIso_of_hom_simple h0
    exact absurd (hW (GrothendieckRing.mk_eq_of_iso
      ((IsPolynomial ι).isoMk (asIso F)))) hst

omit [IsAlgClosed k] in
/-- The powers of a polynomial representation: a representation with the power as class and
coefficients in the power of the coefficient space. -/
theorem exists_power (V : (IsPolynomial ι).FullSubcategory) (i : ℕ) :
    ∃ P : (IsPolynomial ι).FullSubcategory, GrothendieckRing.mk P = GrothendieckRing.mk V ^ i ∧
      Representation.coefficients P.obj.ρ ≤ Representation.coefficients V.obj.ρ ^ i := by
  induction i with
  | zero =>
    refine ⟨𝟙_ _, by rw [GrothendieckRing.mk_unit, pow_zero], ?_⟩
    rw [Submodule.pow_zero]
    rintro _ ⟨φ, rfl⟩
    rw [Submodule.one_eq_span, Submodule.mem_span_singleton]
    exact ⟨φ LinearMap.id, funext fun g => by
      change φ LinearMap.id • (1 : k) = _
      rw [smul_eq_mul, mul_one]
      rfl⟩
  | succ i ih =>
    obtain ⟨P, hP, hc⟩ := ih
    refine ⟨P ⊗ V, by rw [GrothendieckRing.mk_tensor, hP, pow_succ], ?_⟩
    rw [Submodule.pow_succ]
    exact (Representation.coefficients_tprod_le P.obj.ρ V.obj.ρ).trans
      (mul_le_mul' hc le_rfl)

variable {G' : Type v} [Monoid G'] {n' : Type} [Fintype n'] [DecidableEq n']
  {ι' : G' →* Matrix n' n' k}

/-- **Dimensions under maps of representation rings.**  A ring homomorphism between
Grothendieck rings of polynomial representations that sends simple classes to simple classes
cannot send a simple object to one of smaller dimension. -/
theorem finrank_le_of_map_eq
    (σ : GrothendieckRing (IsPolynomial ι).FullSubcategory →+*
      GrothendieckRing (IsPolynomial ι').FullSubcategory)
    (hσ : ∀ b ∈ GrothendieckRing.simpleClasses (IsPolynomial ι).FullSubcategory,
      σ b ∈ GrothendieckRing.simpleClasses (IsPolynomial ι').FullSubcategory)
    (V : (IsPolynomial ι).FullSubcategory) (V' : (IsPolynomial ι').FullSubcategory) [Simple V']
    (hV : σ (GrothendieckRing.mk V) = GrothendieckRing.mk V') :
    Module.finrank k V.obj ≤ Module.finrank k V'.obj := by
  classical
  obtain ⟨f, hf⟩ := Representation.exists_coefficients_eq_span V.obj.ρ
  have hpos : 0 < Module.finrank k V'.obj := by
    refine Nat.pos_of_ne_zero fun h => Simple.not_isZero V' ?_
    exact isZero_of_finrank_eq_zero h
  refine (Nat.pow_le_pow_iff_left (two_ne_zero)).1 (Nat.le_of_pow_le_pow_mul_polynomial
    (a := Module.finrank k V.obj ^ 2) (b := Module.finrank k V'.obj ^ 2)
    (m := Module.finrank k V.obj * Module.finrank k V.obj) (pow_pos hpos 2) fun i => ?_)
  obtain ⟨P, hP, hc⟩ := exists_power V i
  obtain ⟨l, hl, hsum, -⟩ := exists_simple_list P
  let cl := l.map GrothendieckRing.mk
  have hW : ∀ t : {x // x ∈ cl.toFinset}, ∃ W : (IsPolynomial ι).FullSubcategory,
      W ∈ l ∧ GrothendieckRing.mk W = t.1 := fun t => List.mem_map.1 (List.mem_toFinset.1 t.2)
  choose W hWl hWc using hW
  have hW' : ∀ t : {x // x ∈ cl.toFinset}, ∃ W' : (IsPolynomial ι').FullSubcategory,
      Simple W' ∧ GrothendieckRing.mk W' = σ t.1 := fun t => by
    obtain ⟨W', hs, hW'⟩ := hσ t.1 ⟨W t, (hl _ (hWl t)).1, (hWc t).symm⟩
    exact ⟨W', hs, hW'.symm⟩
  choose W' hWs' hWc' using hW'
  let μ : {x // x ∈ cl.toFinset} → ℕ := fun t => cl.count t.1
  have hcl : GrothendieckRing.mk V ^ i = ∑ t, μ t • t.1 := by
    rw [← hP, hsum, Finset.sum_list_count]
    exact (Finset.sum_coe_sort cl.toFinset fun x => cl.count x • x).symm
  have hd : Module.finrank k V.obj ^ i = ∑ t, μ t * Module.finrank k (W t).obj := by
    have h := congrArg (finrankHom ι) hcl
    simp only [map_pow, map_sum, nsmul_eq_mul, map_mul, map_natCast, ← hWc, finrankHom_mk] at h
    exact_mod_cast h
  have he : Module.finrank k V'.obj ^ i = ∑ t, μ t * Module.finrank k (W' t).obj := by
    have h := congrArg (fun x => finrankHom ι' (σ x)) hcl
    have hval : ∀ t : {x // x ∈ cl.toFinset},
        finrankHom ι' (σ t.1) = Module.finrank k (W' t).obj := fun t => by
      rw [← hWc', finrankHom_mk]
    simp only [map_pow, map_sum, nsmul_eq_mul, map_mul, map_natCast, hV, hval, finrankHom_mk] at h
    exact_mod_cast h
  have hfin := Submodule.finrank_pow_le (k := k) f i
  rw [← hf] at hfin
  have := hfin.1
  have hsq : ∑ t, Module.finrank k (W t).obj ^ 2 ≤
      (i + 1) ^ (Module.finrank k V.obj * Module.finrank k V.obj) :=
    (sum_finrank_sq_le W (fun t => (hl _ (hWl t)).1)
      (fun s t h => Subtype.ext ((hWc s).symm.trans (h.trans (hWc t))))
      (Representation.coefficients V.obj.ρ ^ i)
      (fun t => (hl _ (hWl t)).2.trans hc)).trans hfin.2
  have hμ : ∑ t, μ t ^ 2 ≤ (∑ t, μ t * Module.finrank k (W' t).obj) ^ 2 := by
    refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg fun t _ => Nat.zero_le _)
    refine Finset.sum_le_sum fun t _ => Nat.pow_le_pow_left ?_ 2
    refine Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => ?_)
    have := hWs' t
    exact Simple.not_isZero (W' t) (isZero_of_finrank_eq_zero h)
  calc (Module.finrank k V.obj ^ 2) ^ i = (∑ t, μ t * Module.finrank k (W t).obj) ^ 2 := by
        rw [← hd, ← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (∑ t, μ t ^ 2) * ∑ t, Module.finrank k (W t).obj ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (Module.finrank k V'.obj ^ i) ^ 2 *
          (i + 1) ^ (Module.finrank k V.obj * Module.finrank k V.obj) :=
        Nat.mul_le_mul (he ▸ hμ) hsq
    _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm i]

/-- An isomorphism of Grothendieck rings of polynomial representations that maps the simple
classes onto the simple classes preserves the dimensions of the simple objects. -/
theorem finrank_eq_of_ringEquiv
    (σ : GrothendieckRing (IsPolynomial ι).FullSubcategory ≃+*
      GrothendieckRing (IsPolynomial ι').FullSubcategory)
    (hσ : σ '' GrothendieckRing.simpleClasses (IsPolynomial ι).FullSubcategory =
      GrothendieckRing.simpleClasses (IsPolynomial ι').FullSubcategory)
    (V : (IsPolynomial ι).FullSubcategory) (V' : (IsPolynomial ι').FullSubcategory) [Simple V]
    [Simple V'] (hV : σ (GrothendieckRing.mk V) = GrothendieckRing.mk V') :
    Module.finrank k V.obj = Module.finrank k V'.obj := by
  refine le_antisymm
    (finrank_le_of_map_eq σ.toRingHom (fun b hb => hσ ▸ Set.mem_image_of_mem σ hb) V V' hV)
    (finrank_le_of_map_eq σ.symm.toRingHom ?_ V' V (σ.injective ((σ.apply_symm_apply _).trans
      hV.symm)))
  intro b hb
  obtain ⟨a, ha, rfl⟩ := hσ.symm ▸ hb
  exact (σ.symm_apply_apply a).symm ▸ ha

end IsPolynomial

end FDRep
