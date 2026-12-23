import Canon.Other.Proofs.Algebra.CenterSpectrum
import Canon.Other.Proofs.Algebra.CentralCharacter
import Canon.Other.Proofs.Lemmas.Algebra.Center.DimensionBound
import Canon.Other.Proofs.Lemmas.Algebra.IrreducibleSurjective
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Fibres of the central character map

Every character of the centre of a prime algebra finite over its centre is realised, and the
dimensions of the classes realising one character are bounded by any spanning family.
-/

namespace Canon

open Module (End)

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- An element of the centre as an element of the central subalgebra. -/
def toAlgebraCenter (z : Subring.center A) : Subalgebra.center k A :=
  ⟨z.1, z.2⟩

theorem IsCentralCharacter.unique {V : Type*} [AddCommGroup V] [Module k V] [Nontrivial V]
    {ρ : A →ₐ[k] End k V} {τ τ' : Subalgebra.center k A →ₐ[k] k}
    (h : IsCentralCharacter ρ τ) (h' : IsCentralCharacter ρ τ') : τ = τ' :=
  AlgHom.ext fun z => (algebraMap k (End k V)).injective ((h z).symm.trans (h' z))

theorem IsCentralCharacter.map_smul {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : A →ₐ[k] End k V} {τ : Subalgebra.center k A →ₐ[k] k} (h : IsCentralCharacter ρ τ)
    (z : Subring.center A) (a : A) : ρ (z • a) = τ (toAlgebraCenter z) • ρ a := by
  rw [Subring.smul_def, smul_eq_mul, map_mul, Algebra.smul_def]
  exact congrArg (· * ρ a) (h ⟨z.1, z.2⟩)

/-- If a central multiple of every element lies in the span of a family over the centre and the
central factor acts invertibly, the family's images span the image. -/
theorem IsCentralCharacter.apply_mem_span {V ι : Type*} [AddCommGroup V] [Module k V]
    {ρ : A →ₐ[k] End k V} {τ : Subalgebra.center k A →ₐ[k] k} (h : IsCentralCharacter ρ τ)
    {b : ι → A} {c : Subring.center A} (hc : τ (toAlgebraCenter c) ≠ 0) {a : A}
    (ha : c • a ∈ Submodule.span (Subring.center A) (Set.range b)) :
    ρ a ∈ Submodule.span k (Set.range fun i => ρ (b i)) := by
  have key : ∀ x ∈ Submodule.span (Subring.center A) (Set.range b),
      ρ x ∈ Submodule.span k (Set.range fun i => ρ (b i)) := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | smul z x _ hx => rw [h.map_smul]; exact Submodule.smul_mem _ _ hx
  have := key _ ha
  rwa [h.map_smul, Submodule.smul_mem_iff _ hc] at this

/-- The central character of a class, computed on a representative. -/
theorem FinDimIrrep.isCentralCharacter_centralCharacter [IsAlgClosed k] (ρ : FinDimIrrep k A) :
    IsCentralCharacter ρ.rep (Irrep.mk ρ).centralCharacter :=
  (Classical.choose_spec ρ.existsUnique_isCentralCharacter).1

theorem Irrep.exists_rep (x : Irrep k A) : ∃ ρ, Irrep.mk ρ = x :=
  Quotient.exists_rep (s := ⟨FinDimIrrep.IsEquivalent, FinDimIrrep.isEquivalent_equivalence⟩) x

theorem Irrep.mk_eq_mk {ρ σ : FinDimIrrep k A} : Irrep.mk ρ = Irrep.mk σ ↔ ρ.IsEquivalent σ :=
  ⟨fun h => Quotient.exact
      (s := ⟨FinDimIrrep.IsEquivalent, FinDimIrrep.isEquivalent_equivalence⟩) h,
    fun h => Quotient.sound h⟩

theorem Irrep.dim_pos (x : Irrep k A) : 0 < x.dim := by
  obtain ⟨ρ, rfl⟩ := x.exists_rep
  have : Nontrivial (Fin ρ.dim → k) := nontrivial_of_isIrreducible ρ.isIrreducible
  have h := Module.finrank_pos (R := k) (M := Fin ρ.dim → k)
  rw [Module.finrank_fin_fun] at h
  exact h

variable [IsAlgClosed k]

/-- Distinct classes with one central character have squared dimensions summing to at most the
size of a family that spans, up to a central factor invertible at that character. -/
theorem sum_sq_dim_le (τ : Subalgebra.center k A →ₐ[k] k) (s : Finset (Irrep k A))
    (hs : ∀ x ∈ s, x.centralCharacter = τ) {d : ℕ} (b : Fin d → A) (c : Subring.center A)
    (hc : τ (toAlgebraCenter c) ≠ 0)
    (hb : ∀ a, c • a ∈ Submodule.span (Subring.center A) (Set.range b)) :
    ∑ x ∈ s, x.dim ^ 2 ≤ d := by
  classical
  choose rep hrep using fun x : s => x.1.exists_rep
  let Φ : A →ₐ[k] ∀ x : s, End k (Fin (rep x).dim → k) := AlgHom.pi fun x => (rep x).rep
  have hne : Pairwise fun x y => IsEmpty (Representation.Equiv
      ((rep x).rep : A →* End k (Fin (rep x).dim → k))
      ((rep y).rep : A →* End k (Fin (rep y).dim → k))) := fun x y hxy =>
    ⟨fun e => hxy (Subtype.ext (by rw [← hrep x, ← hrep y]; exact Irrep.mk_eq_mk.2 ⟨e⟩))⟩
  have hsurj : Function.Surjective Φ :=
    surjective_pi_of_pairwise_not_equiv (fun x => (rep x).rep) (fun x => (rep x).isIrreducible) hne
  have hτ : ∀ (x : s), IsCentralCharacter (rep x).rep τ := fun x => by
    have := (rep x).isCentralCharacter_centralCharacter
    rwa [hrep x, hs x x.2] at this
  have hspan : ⊤ ≤ Submodule.span k (Set.range fun i => Φ (b i)) := fun f _ => by
    obtain ⟨a, rfl⟩ := hsurj f
    have key : ∀ w ∈ Submodule.span (Subring.center A) (Set.range b),
        Φ w ∈ Submodule.span k (Set.range fun i => Φ (b i)) := fun w hw => by
      induction hw using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      | smul z x _ hx =>
        have e : Φ (z • x) = τ (toAlgebraCenter z) • Φ x :=
          funext fun i => (hτ i).map_smul z x
        rw [e]; exact Submodule.smul_mem _ _ hx
    have e : Φ (c • a) = τ (toAlgebraCenter c) • Φ a := funext fun i => (hτ i).map_smul c a
    have := key _ (hb a)
    rwa [e, Submodule.smul_mem_iff _ hc] at this
  calc ∑ x ∈ s, x.dim ^ 2 = ∑ x : s, (rep x).dim ^ 2 := by
        rw [← Finset.sum_coe_sort s]
        exact Finset.sum_congr rfl fun x _ => by rw [← hrep x]; rfl
    _ = Module.finrank k (∀ x : s, End k (Fin (rep x).dim → k)) := by
        simp [Module.finrank_pi_fintype, Module.finrank_linearMap, sq]
    _ ≤ d := by
        have := finrank_range_le_card (R := k) fun i => Φ (b i)
        rwa [Set.finrank, top_le_iff.1 hspan, finrank_top, Fintype.card_fin] at this

/-- Over a character at which a central factor `c` is invertible, a family that spans up to `c`
and is separated by two-sided combinations maps to a basis of the endomorphisms of the class. -/
theorem FinDimIrrep.linearIndependent_and_span_of_generic {d : ℕ} {c : Subring.center A}
    {b : Fin d → A} (hb : ∀ a, c • a ∈ Submodule.span (Subring.center A) (Set.range b))
    (hsep : ∀ i j, ∃ L : List (A × A),
      ∀ p, (L.map fun q => q.1 * b p * q.2).sum = if p = i then c • b j else 0)
    (ρ : FinDimIrrep k A) (hc : (Irrep.mk ρ).centralCharacter (toAlgebraCenter c) ≠ 0) :
    LinearIndependent k (fun i => ρ.rep (b i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i => ρ.rep (b i)) := by
  classical
  have hτ := ρ.isCentralCharacter_centralCharacter
  have : Nontrivial (Fin ρ.dim → k) := nontrivial_of_isIrreducible ρ.isIrreducible
  have hspan : ⊤ ≤ Submodule.span k (Set.range fun i => ρ.rep (b i)) := fun f _ => by
    obtain ⟨a, rfl⟩ := surjective_of_isIrreducible ρ.isIrreducible f
    exact hτ.apply_mem_span hc (hb a)
  refine ⟨?_, hspan⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨j, hj⟩ : ∃ j, ρ.rep (b j) ≠ 0 := by
    by_contra! h
    have : Submodule.span k (Set.range fun i => ρ.rep (b i)) = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro _ ⟨i, rfl⟩; exact h i
    exact bot_ne_top (this.symm.trans (top_le_iff.1 hspan))
  obtain ⟨L, hL⟩ := hsep i j
  have key : ∀ p, (L.map fun q => ρ.rep q.1 * ρ.rep (b p) * ρ.rep q.2).sum =
      if p = i then (Irrep.mk ρ).centralCharacter (toAlgebraCenter c) • ρ.rep (b j) else 0 := by
    intro p
    have := congrArg ρ.rep (hL p)
    rw [map_list_sum, List.map_map] at this
    simpa [Function.comp_def, apply_ite ρ.rep, hτ.map_smul] using this
  have h1 : ∑ p, g p • (L.map fun q => ρ.rep q.1 * ρ.rep (b p) * ρ.rep q.2).sum = 0 := by
    have h2 : ∀ l : List (A × A),
        ∑ p, g p • (l.map fun q => ρ.rep q.1 * ρ.rep (b p) * ρ.rep q.2).sum =
          (l.map fun q => ρ.rep q.1 * (∑ p, g p • ρ.rep (b p)) * ρ.rep q.2).sum := by
      intro l
      induction l with
      | nil => simp
      | cons q l ih =>
        simp only [List.map_cons, List.sum_cons, smul_add, Finset.sum_add_distrib, ih,
          Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    rw [h2, hg]
    simp
  simp only [key, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    smul_smul] at h1
  exact (mul_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hj)).resolve_right hc

/-- Over a character at which the generic factor is invertible, the squared dimension of a class is
the number of generic basis elements. -/
theorem sq_dim_eq_of_generic {d : ℕ} {c : Subring.center A} {b : Fin d → A}
    (hb : ∀ a, c • a ∈ Submodule.span (Subring.center A) (Set.range b))
    (hsep : ∀ i j, ∃ L : List (A × A),
      ∀ p, (L.map fun q => q.1 * b p * q.2).sum = if p = i then c • b j else 0)
    {x : Irrep k A} (hc : x.centralCharacter (toAlgebraCenter c) ≠ 0) : x.dim ^ 2 = d := by
  obtain ⟨ρ, rfl⟩ := x.exists_rep
  obtain ⟨hli, hspan⟩ := ρ.linearIndependent_and_span_of_generic hb hsep hc
  calc (Irrep.mk ρ).dim ^ 2 = Module.finrank k (End k (Fin ρ.dim → k)) := by
        simp [Module.finrank_linearMap, sq, show (Irrep.mk ρ).dim = ρ.dim from rfl]
    _ = d := by simpa using Module.finrank_eq_card_basis (Module.Basis.mk hli hspan)

/-- At most as many classes share a central character as there are elements spanning over the
centre. -/
theorem encard_fibre_le (τ : Subalgebra.center k A →ₐ[k] k) {r : ℕ} (e : Fin r → A)
    (he : Submodule.span (Subring.center A) (Set.range e) = ⊤) :
    {x : Irrep k A | x.centralCharacter = τ}.encard ≤ r := by
  by_contra h
  obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq (k := (r : ℕ∞) + 1)
    (Order.add_one_le_of_lt (not_le.1 h))
  have htf : t.Finite := Set.finite_of_encard_eq_coe (k := r + 1) (by simpa using htc)
  have hle := sum_sq_dim_le τ htf.toFinset (fun x hx => hts ((Set.Finite.mem_toFinset _).1 hx)) e 1
    (by rw [show toAlgebraCenter (1 : Subring.center A) = (1 : Subalgebra.center k A) from rfl,
      map_one]; exact one_ne_zero) (fun a => by rw [he]; exact Submodule.mem_top)
  have hcard : htf.toFinset.card = r + 1 := by
    have := htf.encard_eq_coe_toFinset_card
    rw [htc] at this
    exact_mod_cast this.symm
  have h1 : htf.toFinset.card ≤ ∑ x ∈ htf.toFinset, x.dim ^ 2 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun x _ => Nat.one_le_pow _ _ x.dim_pos
  omega

/-- A finite-dimensional irreducible representation with central character `τ` gives a class with
that character. -/
theorem exists_irrep_of_isIrreducible {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] {ρ : A →ₐ[k] End k V} (hρ : Representation.IsIrreducible (ρ : A →* End k V))
    {τ : Subalgebra.center k A →ₐ[k] k} (hτ : IsCentralCharacter ρ τ) :
    ∃ x : Irrep k A, x.centralCharacter = τ := by
  have := hρ
  have := nontrivial_of_isIrreducible hρ
  let T : V ≃ₗ[k] (Fin (Module.finrank k V) → k) := (Module.finBasis k V).equivFun
  let σ : A →ₐ[k] End k (Fin (Module.finrank k V) → k) := (T.conjAlgEquiv k).toAlgHom.comp ρ
  have : Nontrivial (Fin (Module.finrank k V) → k) := T.symm.toEquiv.nontrivial
  have hσ : Representation.IsIrreducible (σ : A →* End k (Fin (Module.finrank k V) → k)) :=
    { exists_pair_ne := ⟨⊥, ⊤, fun h =>
        bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
      eq_bot_or_eq_top := fun W => by
        let W' : Subrepresentation (ρ : A →* End k V) :=
          ⟨W.toSubmodule.comap T.toLinearMap, fun a v hv => by
            have h := W.apply_mem_toSubmodule a hv
            simpa [σ, LinearEquiv.conjAlgEquiv_apply] using h⟩
        rcases eq_bot_or_eq_top W' with h | h
        · refine Or.inl (Subrepresentation.toSubmodule_injective ?_)
          have h' : W.toSubmodule.comap T.toLinearMap = ⊥ :=
              congrArg Subrepresentation.toSubmodule h
          rw [← Submodule.map_comap_eq_of_surjective T.surjective W.toSubmodule, h']
          exact Submodule.map_bot _
        · refine Or.inr (Subrepresentation.toSubmodule_injective ?_)
          have h' : W.toSubmodule.comap T.toLinearMap = ⊤ :=
              congrArg Subrepresentation.toSubmodule h
          rw [← Submodule.map_comap_eq_of_surjective T.surjective W.toSubmodule, h',
            Submodule.map_top]
          exact LinearMap.range_eq_top.2 T.surjective }
  refine ⟨Irrep.mk ⟨_, σ, hσ⟩, ?_⟩
  refine (FinDimIrrep.isCentralCharacter_centralCharacter _).unique fun z => ?_
  simp only [σ, AlgHom.comp_apply, hτ z]
  exact (T.conjAlgEquiv k).commutes (τ z)

variable [IsPrimeRing A]

omit [IsPrimeRing A] in
/-- Every character of the centre of an algebra finite over its centre is the central
character of some class. -/
theorem exists_centralCharacter_eq [Module.Finite (Subring.center A) A]
    (τ : Subalgebra.center k A →ₐ[k] k) : ∃ x : Irrep k A, x.centralCharacter = τ := by
  let m : Ideal (Subring.center A) :=
    RingHom.ker (τ.toRingHom.comp
      ({ toFun := toAlgebraCenter
         map_one' := rfl
         map_mul' := fun _ _ => rfl
         map_zero' := rfl
         map_add' := fun _ _ => rfl } : Subring.center A →+* Subalgebra.center k A))
  have hm : ∀ z, z ∈ m ↔ τ (toAlgebraCenter z) = 0 := fun _ => Iff.rfl
  let mA : Submodule (Subring.center A) A := m • ⊤
  let L : Ideal A :=
    { carrier := mA
      add_mem' := mA.add_mem
      zero_mem' := mA.zero_mem
      smul_mem' := fun a x hx => Submodule.smul_induction_on (p := fun x => a • x ∈ mA) hx
        (fun z hz y _ => by rw [smul_eq_mul, mul_smul_comm]
                            exact Submodule.smul_mem_smul hz Submodule.mem_top)
        (fun x y hx hy => by rw [smul_add]; exact mA.add_mem hx hy) }
  have hL : L ≠ ⊤ := fun htop => by
    obtain ⟨z, hz, hz'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m ⊤
      Module.Finite.fg_top fun a _ => (htop.symm ▸ Submodule.mem_top : a ∈ L)
    have hz0 : z = 0 := Subtype.ext (by simpa [Subring.smul_def] using hz' 1 Submodule.mem_top)
    rw [hz0, zero_sub, neg_mem_iff, hm] at hz
    exact one_ne_zero ((map_one τ).symm.trans hz)
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hL
  have : IsSimpleModule A (A ⧸ M) := isSimpleModule_iff_isCoatom.2 hM.out
  let ρ : A →ₐ[k] End k (A ⧸ M) := Algebra.lsmul k k (A ⧸ M)
  have key : ∀ (z : Subalgebra.center k A) (a : A),
      (z : A) * a - algebraMap k A (τ z) * a ∈ M := fun z a => by
    have hzm : (⟨z.1, z.2⟩ : Subring.center A) -
        ⟨algebraMap k A (τ z), (Subalgebra.center k A).algebraMap_mem (τ z)⟩ ∈ m := by
      rw [hm]
      have e : toAlgebraCenter ((⟨z.1, z.2⟩ : Subring.center A) -
          ⟨algebraMap k A (τ z), (Subalgebra.center k A).algebraMap_mem (τ z)⟩) =
          z - algebraMap k (Subalgebra.center k A) (τ z) := rfl
      rw [e, map_sub, τ.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have hin := Submodule.smul_mem_smul hzm
      (Submodule.mem_top : a ∈ (⊤ : Submodule (Subring.center A) A))
    rw [Subring.smul_def, smul_eq_mul, AddSubgroupClass.coe_sub, sub_mul] at hin
    exact hLM hin
  have hmk : ∀ (z : Subalgebra.center k A) (v : A ⧸ M), (z : A) • v = τ z • v := fun z v => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective M v
    rw [← algebraMap_smul A (τ z), ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
    exact (Submodule.Quotient.eq M).2 (key z a)
  have hcc : IsCentralCharacter ρ τ := fun z => LinearMap.ext fun v => hmk z v
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := Subring.center A) (M := A)
  have : Module.Finite k (A ⧸ M) := by
    classical
    refine ⟨⟨G.image (Submodule.Quotient.mk (p := M)), Submodule.eq_top_iff'.2 fun v => ?_⟩⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective M v
    have ha : a ∈ Submodule.span (Subring.center A) (G : Set A) := by
      rw [hG]; exact Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span (Finset.mem_image_of_mem _ hg)
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [Submodule.Quotient.mk_add]; exact Submodule.add_mem _ h₁ h₂
    | smul z x _ hx =>
      have e : (Submodule.Quotient.mk (z • x) : A ⧸ M) =
          τ (toAlgebraCenter z) • Submodule.Quotient.mk x := by
        have := LinearMap.congr_fun (hcc (toAlgebraCenter z)) (Submodule.Quotient.mk x)
        simpa [ρ, toAlgebraCenter, ← Submodule.Quotient.mk_smul, Subring.smul_def] using this
      rw [e]; exact Submodule.smul_mem _ _ hx
  refine exists_irrep_of_isIrreducible ?_ hcc
  have := IsSimpleModule.nontrivial A (A ⧸ M)
  exact
    { exists_pair_ne := ⟨⊥, ⊤, fun h =>
        bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
      eq_bot_or_eq_top := fun W => by
        let W' : Submodule A (A ⧸ M) :=
          { toAddSubmonoid := W.toSubmodule.toAddSubmonoid
            smul_mem' := fun a v hv => W.apply_mem_toSubmodule a hv }
        rcases eq_bot_or_eq_top W' with h | h
        · exact Or.inl (Subrepresentation.toSubmodule_injective
            (SetLike.ext' (congrArg (fun U : Submodule A (A ⧸ M) => (U : Set (A ⧸ M))) h :)))
        · exact Or.inr (Subrepresentation.toSubmodule_injective
            (SetLike.ext' (congrArg (fun U : Submodule A (A ⧸ M) => (U : Set (A ⧸ M))) h :))) }

/-- A class has dimension whose square is at most the rank over the centre. -/
theorem sq_dim_le_rankOverCenter (x : Irrep k A) :
    ((x.dim ^ 2 : ℕ) : Cardinal) ≤ rankOverCenter A := by
  obtain ⟨ρ, rfl⟩ := x.exists_rep
  rw [rankOverCenter_eq_rank]
  exact sq_le_rank_center (LinearMap.toMatrixAlgEquiv'.toAlgHom.comp ρ.rep).toRingHom
    (LinearMap.toMatrixAlgEquiv'.surjective.comp (surjective_of_isIrreducible ρ.isIrreducible))

end Canon
