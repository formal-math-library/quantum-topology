import Canon.LieSuper.DirectSum
import Canon.LieSuper.Basic.Sanity
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Semisimple.Basic

/-!
# Tests for direct sums of Lie superalgebras

The product of a family of Lie superalgebras has componentwise degrees and brackets, its factors
are ideals that bracket trivially with each other, and for Lie algebras it is the product Lie
algebra.  A simple Lie superalgebra is a direct sum of simple ones, and so is `osp(1|2) ⊕ osp(1|2)`,
which is not simple; `gl(1|1)`, the zero algebra and the Lie superalgebras with zero bracket are
not.  A nonzero semisimple Lie algebra of finite dimension is one, with its simple ideals as the
summands, and the summands may be Lie algebras and proper Lie superalgebras at once.
-/

namespace LieSuperalgebraB.DirectSumSanity

open LieSuperalgebraB.Sanity

universe u v

/-! ### The product -/

section Pi

variable {R : Type*} [CommRing R] {ι : Type*} {V : ι → Type*} [∀ k, AddCommGroup (V k)]
  [∀ k, Module R (V k)]

/-- The bracket of a product is taken componentwise. -/
theorem pi_bracket_apply (s : ∀ k, LieSuperalgebraB R (V k)) (x y : ∀ k, V k) (k : ι) :
    (pi s).bracket x y k = (s k).bracket (x k) (y k) :=
  rfl

/-- A family is homogeneous of degree `i` in a product exactly when all its members are. -/
theorem mem_pi_part (s : ∀ k, LieSuperalgebraB R (V k)) (i : ZMod 2) (x : ∀ k, V k) :
    x ∈ (pi s).part i ↔ ∀ k, x k ∈ (s k).part i := by
  constructor
  · exact fun h k => h k (Set.mem_univ k)
  · exact fun h k _ => h k

/-- Elements of two different factors of a product bracket to zero. -/
theorem pi_bracket_single [DecidableEq ι] (s : ∀ k, LieSuperalgebraB R (V k)) {k l : ι}
    (hkl : k ≠ l) (x : V k) (y : V l) :
    (pi s).bracket (Pi.single k x) (Pi.single l y) = 0 := by
  funext m
  rw [pi_bracket_apply]
  by_cases hm : m = k
  · subst hm
    rw [Pi.single_eq_of_ne hkl y, map_zero, Pi.zero_apply]
  · rw [Pi.single_eq_of_ne hm x, map_zero, LinearMap.zero_apply, Pi.zero_apply]

/-- Inside one factor the bracket of a product is the bracket of that factor. -/
theorem pi_bracket_single_single [DecidableEq ι] (s : ∀ k, LieSuperalgebraB R (V k)) (k : ι)
    (x y : V k) :
    (pi s).bracket (Pi.single k x) (Pi.single k y) = Pi.single k ((s k).bracket x y) := by
  funext m
  rw [pi_bracket_apply]
  by_cases hm : m = k
  · subst hm
    simp
  · rw [Pi.single_eq_of_ne hm x, map_zero, LinearMap.zero_apply, Pi.single_eq_of_ne hm]

/-- Each factor of a product is an ideal. -/
theorem isIdeal_range_single [DecidableEq ι] (s : ∀ k, LieSuperalgebraB R (V k)) (k : ι) :
    (pi s).IsIdeal (LinearMap.range (LinearMap.single R V k)) := by
  constructor
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_even_add_odd (s k) x
    have h1 : LinearMap.single R V k a ∈
        LinearMap.range (LinearMap.single R V k) ⊓ (pi s).part 0 := by
      refine Submodule.mem_inf.2 ⟨⟨a, rfl⟩, (mem_pi_part s 0 _).2 fun m => ?_⟩
      by_cases hm : m = k
      · subst hm
        simpa using ha
      · simp [Pi.single_eq_of_ne hm]
    have h2 : LinearMap.single R V k b ∈
        LinearMap.range (LinearMap.single R V k) ⊓ (pi s).part 1 := by
      refine Submodule.mem_inf.2 ⟨⟨b, rfl⟩, (mem_pi_part s 1 _).2 fun m => ?_⟩
      by_cases hm : m = k
      · subst hm
        simpa using hb
      · simp [Pi.single_eq_of_ne hm]
    rw [map_add]
    exact Submodule.add_mem_sup h1 h2
  · rintro x _ ⟨y, rfl⟩
    refine ⟨(s k).bracket (x k) y, ?_⟩
    funext m
    rw [pi_bracket_apply]
    by_cases hm : m = k
    · subst hm
      simp
    · simp [Pi.single_eq_of_ne hm]

end Pi

section PiLie

variable (R : Type*) [CommRing R] {ι : Type*} (L : ι → Type*)
  [∀ k, LieRing (L k)] [∀ k, LieAlgebra R (L k)]

/-- The product of Lie algebras, seen as Lie superalgebras, carries the bracket of the direct sum
of Lie algebras. -/
theorem pi_ofLie_bracket (x y : DirectSum ι L) (k : ι) :
    (pi fun k => ofLie R (L k)).bracket (fun k => x k) (fun k => y k) k = ⁅x, y⁆ k := by
  rw [DirectSum.bracket_apply]
  rfl

/-- The product of Lie algebras, seen as Lie superalgebras, is purely even. -/
theorem pi_ofLie_part_one : (pi fun k => ofLie R (L k)).part 1 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => funext fun k => ?_
  have hk := (mem_pi_part (fun k => ofLie R (L k)) 1 x).1 hx k
  rw [ofLie_part_one] at hk
  exact (Submodule.mem_bot R).1 hk

end PiLie

/-! ### Direct sums of simple Lie superalgebras -/

section DirectSum

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

/-- A simple Lie superalgebra is a direct sum of simple Lie superalgebras, with one summand. -/
theorem IsSimple.isDirectSumOfSimple (g : LieSuperalgebraB R L) (h : g.IsSimple) :
    g.IsDirectSumOfSimple := by
  refine ⟨0, fun _ => L, fun _ => inferInstance, fun _ => inferInstance, fun _ => g, fun _ => h,
    (LinearEquiv.funUnique (Fin 1) R L).symm, fun i x hx => ?_, fun x y => ?_⟩
  · exact (mem_pi_part (fun _ : Fin 1 => g) i _).2 fun k => by simpa using hx
  · funext k
    simp [pi_bracket_apply]

/-- In a direct sum of simple Lie superalgebras only zero is homogeneous and brackets trivially
with everything: the centre is zero. -/
theorem IsDirectSumOfSimple.eq_zero_of_bracket_eq_zero (g : LieSuperalgebraB R L)
    (h : g.IsDirectSumOfSimple) (z : L) (hz : ∀ x : L, g.bracket x z = 0)
    (hhom : z ∈ g.part 0 ∨ z ∈ g.part 1) : z = 0 := by
  classical
  obtain ⟨n, V, _, _, s, hs, e, he, hb⟩ := h
  have hw : e z = 0 := by
    funext k
    refine IsSimple.eq_zero_of_bracket_eq_zero (s k) (hs k) (e z k) (fun v => ?_) ?_
    · have h1 := hb (e.symm (Pi.single k v)) z
      rw [hz, map_zero, LinearEquiv.apply_symm_apply] at h1
      have h2 := congrFun h1 k
      rw [pi_bracket_apply, Pi.single_eq_same] at h2
      exact h2.symm
    · rcases hhom with h0 | h1
      · exact Or.inl ((mem_pi_part s 0 _).1 (he 0 z h0) k)
      · exact Or.inr ((mem_pi_part s 1 _).1 (he 1 z h1) k)
  simpa using hw

/-- A direct sum of simple Lie superalgebras has no nonzero abelian ideal: perfect algebras with
zero centre and a nonzero abelian ideal are excluded. -/
theorem IsDirectSumOfSimple.ideal_eq_bot_of_bracket_eq_zero (g : LieSuperalgebraB R L)
    (h : g.IsDirectSumOfSimple) (I : Submodule R L) (hI : g.IsIdeal I)
    (hab : ∀ x ∈ I, ∀ y ∈ I, g.bracket x y = 0) : I = ⊥ := by
  classical
  obtain ⟨n, V, _, _, s, hs, e, he, hb⟩ := h
  have hsingle : ∀ (k : Fin (n + 1)) (v : V k) (z : L),
      g.bracket (e.symm (Pi.single k v)) z = e.symm (Pi.single k ((s k).bracket v (e z k))) := by
    intro k v z
    apply e.injective
    rw [hb, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    funext m
    rw [pi_bracket_apply]
    by_cases hm : m = k
    · subst hm
      simp
    · simp [Pi.single_eq_of_ne hm]
  have hK : ∀ (k : Fin (n + 1)) (v : V k), e.symm (Pi.single k v) ∈ I → v = 0 := by
    intro k
    set K := I.comap ((e.symm : (∀ k, V k) →ₗ[R] L) ∘ₗ LinearMap.single R V k)
    have hmem : ∀ v, v ∈ K ↔ e.symm (Pi.single k v) ∈ I := fun v => Iff.rfl
    have hKI : (s k).IsIdeal K := by
      refine ⟨fun v hv => ?_, fun x v hv => ?_⟩
      · obtain ⟨a, ha, b, hb', hsum⟩ := Submodule.mem_sup.1 (hI.1 ((hmem v).1 hv))
        rw [Submodule.mem_inf] at ha hb'
        have hadd : e a + e b = Pi.single k v := by
          rw [← map_add, hsum, LinearEquiv.apply_symm_apply]
        have ha0 := (mem_pi_part s 0 _).1 (he 0 a ha.2)
        have hb1 := (mem_pi_part s 1 _).1 (he 1 b hb'.2)
        have hoff : ∀ m, m ≠ k → e a m = 0 ∧ e b m = 0 := by
          intro m hm
          have hm0 : e a m + e b m = 0 := by
            rw [← Pi.add_apply, hadd, Pi.single_eq_of_ne hm]
          have ha' : e a m = 0 := Submodule.disjoint_def.1 (s m).isCompl.disjoint _ (ha0 m) (by
            rw [eq_neg_of_add_eq_zero_left hm0]
            exact neg_mem (hb1 m))
          exact ⟨ha', by simpa [ha'] using hm0⟩
        have hea : Pi.single k (e a k) = e a := funext fun m => by
          by_cases hm : m = k
          · subst hm
            simp
          · rw [Pi.single_eq_of_ne hm, (hoff m hm).1]
        have heb : Pi.single k (e b k) = e b := funext fun m => by
          by_cases hm : m = k
          · subst hm
            simp
          · rw [Pi.single_eq_of_ne hm, (hoff m hm).2]
        refine Submodule.mem_sup.2 ⟨e a k, ⟨(hmem _).2 ?_, ha0 k⟩, e b k, ⟨(hmem _).2 ?_, hb1 k⟩, ?_⟩
        · rw [hea, LinearEquiv.symm_apply_apply]
          exact ha.1
        · rw [heb, LinearEquiv.symm_apply_apply]
          exact hb'.1
        · rw [← Pi.add_apply, hadd, Pi.single_eq_same]
      · have h1 := hsingle k x (e.symm (Pi.single k v))
        rw [LinearEquiv.apply_symm_apply, Pi.single_eq_same] at h1
        exact (hmem _).2 (h1 ▸ hI.2 _ _ ((hmem v).1 hv))
    rcases (hs k).2 K hKI with h0 | h1
    · intro v hv
      exact (Submodule.eq_bot_iff _).1 h0 v ((hmem v).2 hv)
    · obtain ⟨⟨x, y, hxy⟩, -⟩ := hs k
      have hx : e.symm (Pi.single k x) ∈ I := (hmem x).1 (h1 ▸ Submodule.mem_top)
      have hy : e.symm (Pi.single k y) ∈ I := (hmem y).1 (h1 ▸ Submodule.mem_top)
      have h2 := hsingle k x (e.symm (Pi.single k y))
      rw [hab _ hx _ hy, LinearEquiv.apply_symm_apply, Pi.single_eq_same] at h2
      exact absurd (Pi.single_eq_zero_iff.1 (e.symm.map_eq_zero_iff.1 h2.symm)) hxy
  have hhom : ∀ z ∈ I, z ∈ g.part 0 ∨ z ∈ g.part 1 → z = 0 := by
    intro z hz hpart
    have hw : e z = 0 := funext fun k => by
      refine IsSimple.eq_zero_of_bracket_eq_zero (s k) (hs k) (e z k) (fun v => hK k _ ?_) ?_
      · rw [← hsingle]
        exact hI.2 _ _ hz
      · rcases hpart with h0 | h1
        · exact Or.inl ((mem_pi_part s 0 _).1 (he 0 z h0) k)
        · exact Or.inr ((mem_pi_part s 1 _).1 (he 1 z h1) k)
    simpa using hw
  refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
  obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.mem_sup.1 (hI.1 hz)
  rw [Submodule.mem_inf] at ha hb'
  rw [hhom a ha.1 (Or.inl ha.2), hhom b hb'.1 (Or.inr hb'.2), add_zero]

/-- A direct sum of simple Lie superalgebras has a nonzero bracket: the zero algebra and the
abelian ones are excluded. -/
theorem IsDirectSumOfSimple.exists_bracket_ne_zero (g : LieSuperalgebraB R L)
    (h : g.IsDirectSumOfSimple) : ∃ x y : L, g.bracket x y ≠ 0 := by
  classical
  obtain ⟨n, V, _, _, s, hs, e, he, hb⟩ := h
  obtain ⟨⟨x, y, hxy⟩, -⟩ := hs 0
  refine ⟨e.symm (Pi.single 0 x), e.symm (Pi.single 0 y), fun h0 => hxy ?_⟩
  have h1 := hb (e.symm (Pi.single 0 x)) (e.symm (Pi.single 0 y))
  rw [h0, map_zero, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h1
  have h2 := congrFun h1 0
  rw [pi_bracket_apply, Pi.single_eq_same, Pi.single_eq_same] at h2
  exact h2.symm

/-- Being a direct sum of simple Lie superalgebras is invariant under isomorphism. -/
theorem IsIsomorphic.isDirectSumOfSimple {L' : Type v} [AddCommGroup L'] [Module R L']
    {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'} (h : g.IsIsomorphic g')
    (hg : g'.IsDirectSumOfSimple) : g.IsDirectSumOfSimple := by
  obtain ⟨n, V, i1, i2, s, hs, hiso⟩ := hg
  exact ⟨n, V, i1, i2, s, hs, IsIsomorphic.trans h hiso⟩

/-- A direct sum of simple Lie superalgebras is perfect: the brackets span the whole algebra. -/
theorem IsDirectSumOfSimple.span_bracket_eq_top (g : LieSuperalgebraB R L)
    (h : g.IsDirectSumOfSimple) : Submodule.span R {z | ∃ x y : L, g.bracket x y = z} = ⊤ := by
  classical
  obtain ⟨n, V, _, _, s, hs, e, he, hb⟩ := h
  refine eq_top_iff.2 fun z _ => ?_
  have hz : z = ∑ k, e.symm (Pi.single k (e z k)) := by
    rw [← map_sum, Finset.univ_sum_single, LinearEquiv.symm_apply_apply]
  rw [hz]
  refine Submodule.sum_mem _ fun k _ => ?_
  have hle : Submodule.span R {w | ∃ a b : V k, (s k).bracket a b = w} ≤
      (Submodule.span R {z | ∃ x y : L, g.bracket x y = z}).comap
        ((e.symm : (∀ k, V k) →ₗ[R] L) ∘ₗ LinearMap.single R V k) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, rfl⟩
    refine Submodule.subset_span ⟨e.symm (Pi.single k a), e.symm (Pi.single k b), ?_⟩
    apply e.injective
    rw [hb, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    simp [pi_bracket_single_single]
  rw [IsSimple.span_bracket_eq_top (s k) (hs k)] at hle
  exact hle Submodule.mem_top

end DirectSum

section Zero

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

/-- The zero Lie superalgebra, the empty direct sum, is not counted. -/
theorem not_isDirectSumOfSimple_of_subsingleton [Subsingleton L] (g : LieSuperalgebraB R L) :
    ¬g.IsDirectSumOfSimple := fun h => by
  obtain ⟨x, y, hxy⟩ := IsDirectSumOfSimple.exists_bracket_ne_zero g h
  exact hxy (Subsingleton.elim _ _)

/-- The direct sum of any finite, nonempty family of simple Lie superalgebras, on whatever index
type, is a direct sum of simple Lie superalgebras. -/
theorem pi_isDirectSumOfSimple {ι : Type} [Finite ι] [Nonempty ι] {V : ι → Type v}
    [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)] (s : ∀ k, LieSuperalgebraB R (V k))
    (hs : ∀ k, (s k).IsSimple) : (pi s).IsDirectSumOfSimple := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := by
    rcases m with _ | n
    · exact (IsEmpty.false (e (Classical.arbitrary ι))).elim
    · exact ⟨n, rfl⟩
  refine ⟨n, fun k => V (e.symm k), fun _ => inferInstance, fun _ => inferInstance,
    fun k => s (e.symm k), fun k => hs _, (LinearEquiv.piCongrLeft R V e.symm).symm,
    fun i x hx => (mem_pi_part (fun k => s (e.symm k)) i _).2 fun k => ?_,
    fun x y => funext fun k => ?_⟩
  · exact (mem_pi_part s i x).1 hx (e.symm k)
  · rfl

end Zero

section Semisimple

variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- A nonzero semisimple Lie algebra of finite dimension is a direct sum of simple Lie
superalgebras: the summands are its minimal ideals. -/
theorem ofLie_isDirectSumOfSimple [LieAlgebra.IsSemisimple K L] [Nontrivial L] :
    (ofLie K L).IsDirectSumOfSimple := by
  classical
  set S : Set (LieIdeal K L) := {I | IsAtom I}
  have hI : iSupIndep (fun I : S => (I : LieIdeal K L)) :=
    (sSupIndep_iff _).1 LieAlgebra.IsSemisimple.sSupIndep_isAtom
  have hfin : Finite S := WellFoundedGT.finite_of_iSupIndep hI fun I => I.2.1
  have hne : Nonempty S := by
    by_contra h
    have hS : S = ∅ := Set.isEmpty_coe_sort.1 (not_nonempty_iff.1 h)
    have htop := LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := L)
    change sSup S = ⊤ at htop
    rw [hS, sSup_empty] at htop
    exact bot_ne_top htop
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := by
    rcases m with _ | n
    · exact (IsEmpty.false (e (Classical.arbitrary S))).elim
    · exact ⟨n, rfl⟩
  let A : Fin (n + 1) → LieIdeal K L := fun k => (e.symm k : LieIdeal K L)
  have hA : iSupIndep A := hI.comp e.symm.injective
  have htop : ⨆ k, A k = ⊤ := by
    rw [show (⨆ k, A k) = ⨆ I : S, (I : LieIdeal K L) from
      e.symm.surjective.iSup_comp _, ← sSup_eq_iSup']
    exact LieAlgebra.IsSemisimple.sSup_atoms_eq_top
  have hint : DirectSum.IsInternal fun k => (A k).toSubmodule :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (LieSubmodule.iSupIndep_toSubmodule.2 hA) (by
        rw [← LieSubmodule.iSup_toSubmodule, htop, LieSubmodule.top_toSubmodule])
  let φ : (∀ k, A k) →ₗ[K] L := ∑ k, (A k).toSubmodule.subtype ∘ₗ LinearMap.proj k
  have hφ : ∀ f, φ f = ∑ k, (f k : L) := fun f => by simp [φ]
  let ψ : (DirectSum (Fin (n + 1)) fun k => A k) ≃ₗ[K] L :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap fun k => (A k).toSubmodule) hint
  let E : (∀ k, A k) ≃ₗ[K] L :=
    (DirectSum.linearEquivFunOnFintype K (Fin (n + 1)) fun k => A k).symm.trans ψ
  have hE : ∀ f, E f = φ f := fun f => by
    have h : (E : (∀ k, A k) →ₗ[K] L) = φ := by
      refine LinearMap.pi_ext fun k x => ?_
      rw [hφ, Finset.sum_eq_single k (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp),
        Pi.single_eq_same]
      simp only [E, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
      erw [DirectSum.linearEquivFunOnFintype_symm_single]
      exact DirectSum.coeLinearMap_of (fun k => (A k).toSubmodule) k x
    exact LinearMap.congr_fun h f
  refine ⟨n, fun k => A k, fun _ => inferInstance, fun _ => inferInstance,
    fun k => ofLie K (A k), fun k => (ofLie_isSimple_iff K _).2
      (LieAlgebra.IsSemisimple.isSimple_of_isAtom _ (e.symm k).2),
    E.symm, fun i x hx => ?_, fun x y => E.injective ?_⟩
  · rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · exact (mem_pi_part (fun k => ofLie K (A k)) 0 _).2 fun k => by simp [ofLie]
    · rw [ofLie_part_one] at hx
      rw [(Submodule.mem_bot K).1 hx, map_zero]
      exact Submodule.zero_mem _
  · obtain ⟨f, rfl⟩ := E.surjective x
    obtain ⟨g, rfl⟩ := E.surjective y
    simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, ofLie_bracket]
    rw [hE, hE, hE, hφ, hφ, hφ, sum_lie]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lie_sum, Finset.sum_eq_single k _ (by simp)]
    · rw [pi_bracket_apply, ofLie_bracket]
      rfl
    intro l _ hl
    have hmem : ⁅(f k : L), (g l : L)⁆ ∈ A k ⊓ A l :=
      LieSubmodule.mem_inf _ _ _ |>.2
        ⟨lie_mem_left K L (A k) _ _ (f k).2, (A l).lie_mem (g l).2⟩
    rw [disjoint_iff.1 (hA.pairwiseDisjoint (Ne.symm hl))] at hmem
    exact (LieSubmodule.mem_bot _).1 hmem

end Semisimple

/-- `osp(1|2) ⊕ osp(1|2)` is a direct sum of simple Lie superalgebras. -/
theorem pi_osp12_isDirectSumOfSimple :
    (pi fun _ : Fin 2 => osp12).IsDirectSumOfSimple :=
  ⟨1, fun _ => Fin 5 → ℚ, fun _ => inferInstance, fun _ => inferInstance, fun _ => osp12,
    fun _ => osp12_isSimple, isIsomorphic_refl _⟩

/-- `osp(1|2) ⊕ osp(1|2)` is not simple: the first summand is a proper nonzero ideal. -/
theorem pi_osp12_not_isSimple : ¬(pi fun _ : Fin 2 => osp12).IsSimple := by
  intro h
  rcases h.2 _ (isIdeal_range_single (fun _ : Fin 2 => osp12) 0) with h0 | h1
  · have hmem : (Pi.single 0 ![1, 0, 0, 0, 0] : Fin 2 → Fin 5 → ℚ) ∈
        (⊥ : Submodule ℚ (Fin 2 → Fin 5 → ℚ)) := by
      rw [← h0]
      exact ⟨![1, 0, 0, 0, 0], rfl⟩
    have h00 := congrFun (congrFun ((Submodule.mem_bot ℚ).1 hmem) 0) 0
    simp at h00
  · have hmem : (Pi.single 1 ![1, 0, 0, 0, 0] : Fin 2 → Fin 5 → ℚ) ∈
        LinearMap.range (LinearMap.single ℚ (fun _ : Fin 2 => Fin 5 → ℚ) 0) := by
      rw [h1]
      exact Submodule.mem_top
    obtain ⟨y, hy⟩ := hmem
    have h10 := congrFun (congrFun hy 1) 0
    simp at h10

/-- `gl(1|1)` is not a direct sum of simple Lie superalgebras: the identity matrix is central. -/
theorem gl11_not_isDirectSumOfSimple : ¬gl11.IsDirectSumOfSimple := by
  intro h
  have hH := IsDirectSumOfSimple.eq_zero_of_bracket_eq_zero gl11 h H gl11_bracket_H
    (Or.inl H_mem_even)
  have h00 := congrFun (congrFun hH 0) 0
  simp [H] at h00

/-- A Lie superalgebra with zero bracket is not a direct sum of simple Lie superalgebras. -/
theorem abelian11_not_isDirectSumOfSimple : ¬abelian11.IsDirectSumOfSimple := by
  intro h
  obtain ⟨x, y, hxy⟩ := IsDirectSumOfSimple.exists_bracket_ne_zero abelian11 h
  exact hxy rfl

end LieSuperalgebraB.DirectSumSanity
