/-
Complexes of free abelian groups with isomorphic homology and equal ranks.
-/
import Canon.Lemmas.Khovanov.Odd.GradedBasis
import Canon.Lemmas.StandardForms.OddMutation.SubmodulePair
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Complexes determined by their homology

A bounded complex of free abelian groups of finite rank is determined up to isomorphism by the
ranks of its groups and by its homology: the cycles split off, and the boundaries inside the
cycles are determined by `StandardForms.OddMutation.exists_linearEquiv_map_eq`.

* `StandardForms.OddMutation.exists_piece_equivs`: the isomorphisms, degree by degree.
* `StandardForms.OddMutation.exists_linearEquiv_of_homology`: for a finite bigraded basis.
-/

open Module

namespace StandardForms.OddMutation

universe u v

variable {M : Type u} [AddCommGroup M] {M' : Type v} [AddCommGroup M']

/-- The cycles of a piece. -/
abbrev cyclesOf (d : M →ₗ[ℤ] M) (S : Submodule ℤ M) : Submodule ℤ M := LinearMap.ker d ⊓ S

/-- The cycles of a piece modulo the boundaries of the preceding one. -/
abbrev homologyOf (d : M →ₗ[ℤ] M) (S T : Submodule ℤ M) : Type u :=
  ↥(cyclesOf d S) ⧸ (T.map d).comap (cyclesOf d S).subtype

/-- A piece is its cycles and its boundaries. -/
theorem exists_splitting [Module.Free ℤ M] [Module.Finite ℤ M] (d : M →ₗ[ℤ] M)
    (S : Submodule ℤ M) :
    ∃ e : ↥S ≃ₗ[ℤ] ↥(cyclesOf d S) × ↥(S.map d),
      (∀ x, ((e x).2 : M) = d x) ∧ ∀ x : S, d x = 0 → ((e x).1 : M) = x := by
  let f : ↥S →ₗ[ℤ] ↥(S.map d) := d.submoduleMap S
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (d.submoduleMap_surjective S))
  have hds : ∀ y, d (s y : M) = (y : M) := fun y =>
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  have hmem : ∀ x : S, ((x : M) - (s (f x) : M)) ∈ cyclesOf d S := fun x =>
    ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hds]; exact sub_self (d (x : M)),
      S.sub_mem x.2 (s (f x)).2⟩
  refine ⟨{ toFun := fun x => (⟨_, hmem x⟩, f x)
            map_add' := fun x y => by
              ext <;> simp [add_sub_add_comm]
            map_smul' := fun c x => by
              ext <;> simp [smul_sub]
            invFun := fun p => ⟨(p.1 : M) + s p.2, S.add_mem p.1.2.2 (s p.2).2⟩
            left_inv := fun x => by ext; simp
            right_inv := fun p => ?_ }, fun x => rfl, fun x hx => ?_⟩
  · have e : f ⟨(p.1 : M) + s p.2, S.add_mem p.1.2.2 (s p.2).2⟩ = p.2 := by
      refine Subtype.ext ?_
      show d ((p.1 : M) + s p.2) = _
      rw [map_add, LinearMap.mem_ker.1 p.1.2.1, hds, zero_add]
    ext <;> simp [e]
  · have e : f x = 0 := Subtype.ext hx
    show (x : M) - s (f x) = x
    rw [e, map_zero, Submodule.coe_zero, sub_zero]

/-- The rank of a piece. -/
theorem finrank_piece [Module.Free ℤ M] [Module.Finite ℤ M] (d : M →ₗ[ℤ] M) (S : Submodule ℤ M) :
    finrank ℤ S = finrank ℤ (cyclesOf d S) + finrank ℤ (S.map d) := by
  obtain ⟨e, -⟩ := exists_splitting d S
  rw [e.finrank_eq, Module.finrank_prod]

/-- The rank of the cycles. -/
theorem finrank_cyclesOf [Module.Free ℤ M] [Module.Finite ℤ M] (d : M →ₗ[ℤ] M)
    {S T : Submodule ℤ M} (h : T.map d ≤ cyclesOf d S) :
    finrank ℤ (cyclesOf d S) = finrank ℤ (homologyOf d S T) + finrank ℤ (T.map d) := by
  rw [← (Submodule.comapSubtypeEquivOfLe h).finrank_eq]
  exact (Submodule.finrank_quotient_add_finrank _).symm

/-- **Degree by degree.**  Two complexes of free groups that vanish in low degrees, with equal
ranks and isomorphic homology, have isomorphisms of all pieces that commute with the
differentials. -/
theorem exists_piece_equivs [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M']
    [Module.Finite ℤ M'] (d : M →ₗ[ℤ] M) (d' : M' →ₗ[ℤ] M') (P : ℤ → Submodule ℤ M)
    (P' : ℤ → Submodule ℤ M') (hP : ∀ i, ∀ x ∈ P i, d x ∈ P (i + 1))
    (hP' : ∀ i, ∀ x ∈ P' i, d' x ∈ P' (i + 1)) (hdd : ∀ i, ∀ x ∈ P i, d (d x) = 0)
    (hdd' : ∀ i, ∀ x ∈ P' i, d' (d' x) = 0) (i₀ : ℤ) (hlow : ∀ i ≤ i₀, P i = ⊥ ∧ P' i = ⊥)
    (hrank : ∀ i, finrank ℤ (P i) = finrank ℤ (P' i))
    (hH : ∀ i, Nonempty (homologyOf d (P i) (P (i - 1)) ≃+ homologyOf d' (P' i) (P' (i - 1)))) :
    ∃ φ : ∀ i, ↥(P i) ≃ₗ[ℤ] ↥(P' i), ∀ i (x : P i),
      (φ (i + 1) ⟨d x, hP i x x.2⟩ : M') = d' (φ i x) := by
  have hle : ∀ i, (P (i - 1)).map d ≤ cyclesOf d (P i) := by
    rintro i _ ⟨x, hx, rfl⟩
    exact ⟨hdd _ x hx, by simpa using hP _ x hx⟩
  have hle' : ∀ i, (P' (i - 1)).map d' ≤ cyclesOf d' (P' i) := by
    rintro i _ ⟨x, hx, rfl⟩
    exact ⟨hdd' _ x hx, by simpa using hP' _ x hx⟩
  -- the boundaries have equal ranks
  have hB : ∀ i, finrank ℤ ((P i).map d) = finrank ℤ ((P' i).map d') := by
    have hlow' : ∀ i ≤ i₀, finrank ℤ ((P i).map d) = finrank ℤ ((P' i).map d') := fun i hi => by
      rw [(hlow i hi).1, (hlow i hi).2, Submodule.map_bot, Submodule.map_bot, finrank_bot,
        finrank_bot]
    intro i
    rcases le_total i i₀ with hi | hi
    · exact hlow' i hi
    induction i, hi using Int.leInduction with
    | base => exact hlow' i₀ le_rfl
    | succ i _ ih =>
      obtain ⟨e⟩ := hH (i + 1)
      have h1 := finrank_piece d (P (i + 1))
      have h2 := finrank_piece d' (P' (i + 1))
      have h3 := finrank_cyclesOf d (hle (i + 1))
      have h4 := finrank_cyclesOf d' (hle' (i + 1))
      have h5 := e.toIntLinearEquiv.finrank_eq
      have h6 := hrank (i + 1)
      rw [add_sub_cancel_right] at h3 h4 h5
      omega
  -- the cycles with their boundaries
  have hpair : ∀ i, ∃ ψ : ↥(cyclesOf d (P i)) ≃ₗ[ℤ] ↥(cyclesOf d' (P' i)),
      ∀ z : ↥(cyclesOf d (P i)), (z : M) ∈ (P (i - 1)).map d ↔ (ψ z : M') ∈ (P' (i - 1)).map d' := by
    intro i
    obtain ⟨e⟩ := hH i
    have hz : finrank ℤ (cyclesOf d (P i)) = finrank ℤ (cyclesOf d' (P' i)) := by
      rw [finrank_cyclesOf d (hle i), finrank_cyclesOf d' (hle' i), hB,
        e.toIntLinearEquiv.finrank_eq]
    obtain ⟨ψ, hψ⟩ := exists_linearEquiv_map_eq _ _ hz e.toIntLinearEquiv
    refine ⟨ψ, fun z => ?_⟩
    have h : ψ z ∈ ((P' (i - 1)).map d').comap (cyclesOf d' (P' i)).subtype ↔
        z ∈ ((P (i - 1)).map d).comap (cyclesOf d (P i)).subtype := by
      rw [← hψ, Submodule.mem_map_equiv, ψ.symm_apply_apply]
    exact h.symm
  choose ψ hψ using hpair
  -- the boundaries leaving a piece
  have hχ : ∀ i, ∃ χ : ↥((P i).map d) ≃ₗ[ℤ] ↥((P' i).map d'), ∀ (y : ↥((P i).map d))
      (hy : (y : M) ∈ cyclesOf d (P (i + 1))), (χ y : M') = ψ (i + 1) ⟨y, hy⟩ := by
    intro i
    have h := hle (i + 1)
    have h' := hle' (i + 1)
    rw [add_sub_cancel_right] at h h'
    have hz : ∀ z : ↥(cyclesOf d (P (i + 1))), (z : M) ∈ (P i).map d ↔ (ψ (i + 1) z : M') ∈ (P' i).map d' := fun z => by
      have := hψ (i + 1) z
      rwa [add_sub_cancel_right] at this
    refine ⟨
      { toFun := fun y => ⟨ψ (i + 1) ⟨y, h y.2⟩, (hz _).1 y.2⟩
        map_add' := fun x y => Subtype.ext (congrArg Subtype.val
          ((ψ (i + 1)).map_add ⟨x, h x.2⟩ ⟨y, h y.2⟩) :)
        map_smul' := fun c x => Subtype.ext (congrArg Subtype.val
          ((ψ (i + 1)).map_smul c ⟨x, h x.2⟩) :)
        invFun := fun y => ⟨(ψ (i + 1)).symm ⟨y, h' y.2⟩, (hz _).2 (by simp [y.2])⟩
        left_inv := fun y => by ext; simp
        right_inv := fun y => by ext; simp }, fun y hy => rfl⟩
  choose χ hχ using hχ
  choose e he1 he2 using fun i => exists_splitting d (P i)
  choose e' he1' he2' using fun i => exists_splitting d' (P' i)
  refine ⟨fun i => (e i).trans (((ψ i).prodCongr (χ i)).trans (e' i).symm), fun i x => ?_⟩
  have hx0 : d (d x) = 0 := hdd i x x.2
  have hd : ∀ j (y : P j), d' ((e' j).symm ((ψ j).prodCongr (χ j) (e j y)) : M') =
      (χ j (e j y).2 : M') := fun j y => by
    rw [← he1' j, LinearEquiv.apply_symm_apply]
    rfl
  have hz : ∀ y : P (i + 1), d y = 0 → (e (i + 1) y).2 = 0 := fun y hy =>
    Subtype.ext ((he1 _ y).trans hy)
  -- the image of the boundary is a cycle with no boundary part
  have key : (((e' (i + 1)).symm ((ψ (i + 1)).prodCongr (χ (i + 1))
      (e (i + 1) ⟨d x, hP i x x.2⟩))) : M') =
      (ψ (i + 1) (e (i + 1) ⟨d x, hP i x x.2⟩).1 : M') := by
    set y : P (i + 1) := ⟨d x, hP i x x.2⟩ with hy
    set w := ψ (i + 1) (e (i + 1) y).1 with hw
    have hwP : (w : M') ∈ P' (i + 1) := w.2.2
    have h0 : (e (i + 1) y).2 = 0 := hz y hx0
    rw [show (ψ (i + 1)).prodCongr (χ (i + 1)) (e (i + 1) y) = (w, 0) by
      rw [LinearEquiv.prodCongr_apply, h0, map_zero]]
    have : e' (i + 1) ⟨w, hwP⟩ = (w, 0) :=
      Prod.ext (Subtype.ext (he2' _ _ (LinearMap.mem_ker.1 w.2.1)))
        (Subtype.ext ((he1' _ _).trans (LinearMap.mem_ker.1 w.2.1)))
    rw [← this, LinearEquiv.symm_apply_apply]
  simp only [LinearEquiv.trans_apply]
  rw [key, hd i x, hχ i (e i x).2 (by
    rw [he1]
    exact ⟨hx0, hP i x x.2⟩)]
  congr 2
  exact Subtype.ext ((he2 _ _ hx0).trans (he1 i x).symm)

variable {X X' : Type*} [Fintype X] [Fintype X']

/-- **A complex with a finite bigraded basis is determined by ranks and homology.** -/
theorem exists_linearEquiv_of_homology (b : Basis X ℤ M) (b' : Basis X' ℤ M')
    (deg : X → ℤ × ℤ) (deg' : X' → ℤ × ℤ) (d : M →ₗ[ℤ] M) (d' : M' →ₗ[ℤ] M')
    (P : ℤ → ℤ → Submodule ℤ M) (P' : ℤ → ℤ → Submodule ℤ M')
    (hmem : ∀ i j, ∀ f : M, f ∈ P i j ↔ ∀ x, b.repr f x ≠ 0 → deg x = (i, j))
    (hmem' : ∀ i j, ∀ f : M', f ∈ P' i j ↔ ∀ x, b'.repr f x ≠ 0 → deg' x = (i, j))
    (hP : ∀ i j, ∀ f ∈ P i j, d f ∈ P (i + 1) j) (hP' : ∀ i j, ∀ f ∈ P' i j, d' f ∈ P' (i + 1) j)
    (hdd : ∀ i j, ∀ f ∈ P i j, d (d f) = 0) (hdd' : ∀ i j, ∀ f ∈ P' i j, d' (d' f) = 0)
    (hcard : ∀ p, Nat.card {x // deg x = p} = Nat.card {x // deg' x = p})
    (hH : ∀ i j, Nonempty
      (homologyOf d (P i j) (P (i - 1) j) ≃+ homologyOf d' (P' i j) (P' (i - 1) j))) :
    ∃ Φ : M ≃ₗ[ℤ] M', (∀ i j, (P i j).map Φ.toLinearMap = P' i j) ∧
      ∀ x, Φ (d x) = d' (Φ x) := by
  have := Module.Free.of_basis b
  have := Module.Free.of_basis b'
  have := Module.Finite.of_basis b
  have := Module.Finite.of_basis b'
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (∀ x, -(n : ℤ) < (deg x).1) ∧ ∀ x, -(n : ℤ) < (deg' x).1 := by
    refine ⟨∑ x, (deg x).1.natAbs + ∑ x, (deg' x).1.natAbs + 1, fun x => ?_, fun x => ?_⟩
    · have := Finset.single_le_sum (f := fun y => (deg y).1.natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x)
      omega
    · have := Finset.single_le_sum (f := fun y => (deg' y).1.natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x)
      omega
  have hlow : ∀ j, ∀ i ≤ -(n : ℤ), P i j = ⊥ ∧ P' i j = ⊥ := fun j i hi =>
    ⟨eq_bot_iff.2 fun f hf => (Submodule.mem_bot ℤ).2 (b.repr.map_eq_zero_iff.1 (Finsupp.ext
        fun x => by
          by_contra h
          have h' := ((hmem i j f).1 hf x h)
          have := hn.1 x
          rw [h'] at this
          omega)),
      eq_bot_iff.2 fun f hf => (Submodule.mem_bot ℤ).2 (b'.repr.map_eq_zero_iff.1 (Finsupp.ext
        fun x => by
          by_contra h
          have h' := ((hmem' i j f).1 hf x h)
          have := hn.2 x
          rw [h'] at this
          omega))⟩
  have hrank : ∀ i j, finrank ℤ (P i j) = finrank ℤ (P' i j) := fun i j => by
    rw [KhovanovOdd.finrank_of_mem_iff_repr b (P i j) (fun x => deg x = (i, j)) (hmem i j),
      KhovanovOdd.finrank_of_mem_iff_repr b' (P' i j) (fun x => deg' x = (i, j)) (hmem' i j),
      hcard]
  have hex : ∀ j, ∃ φ : ∀ i, ↥(P i j) ≃ₗ[ℤ] ↥(P' i j), ∀ i (x : P i j),
      (φ (i + 1) ⟨d x, hP i j x x.2⟩ : M') = d' (φ i x) := fun j =>
    exists_piece_equivs d d' (P · j) (P' · j) (hP · j) (hP' · j) (hdd · j) (hdd' · j) (-(n : ℤ))
      (hlow j) (hrank · j) (hH · j)
  choose φ hφ using hex
  have hb : ∀ x, b x ∈ P (deg x).1 (deg x).2 := fun x => (hmem _ _ _).2 fun y hy => by
    classical
    rw [b.repr_self, Finsupp.single_apply] at hy
    split_ifs at hy with h
    · rw [← h]
    · exact absurd rfl hy
  have hb' : ∀ x, b' x ∈ P' (deg' x).1 (deg' x).2 := fun x => (hmem' _ _ _).2 fun y hy => by
    classical
    rw [b'.repr_self, Finsupp.single_apply] at hy
    split_ifs at hy with h
    · rw [← h]
    · exact absurd rfl hy
  let F : M →ₗ[ℤ] M' := b.constr ℤ fun x => (φ (deg x).2 (deg x).1 ⟨b x, hb x⟩ : M')
  let G : M' →ₗ[ℤ] M := b'.constr ℤ fun x => ((φ (deg' x).2 (deg' x).1).symm ⟨b' x, hb' x⟩ : M)
  have hF : ∀ i j (f : P i j), F f = φ j i f := by
    intro i j f
    conv_lhs => rw [← b.sum_repr (f : M)]
    have e : f = ∑ x, if h : deg x = (i, j)
        then b.repr (f : M) x • (⟨b x, by simpa [h] using hb x⟩ : P i j) else 0 := by
      refine Subtype.ext ?_
      rw [Submodule.coe_sum]
      conv_lhs => rw [← b.sum_repr (f : M)]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with h
      · rfl
      · rw [not_not.1 (mt ((hmem i j f).1 f.2 x) h), zero_smul]; rfl
    conv_rhs => rw [e, map_sum, Submodule.coe_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, show F (b x) = _ from b.constr_basis ℤ _ x]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ : (deg x).1 = i ∧ (deg x).2 = j := by simp [h]
      rw [← Submodule.coe_smul, ← map_smul]
    · rw [not_not.1 (mt ((hmem i j f).1 f.2 x) h), zero_smul, map_zero]; rfl
  have hG : ∀ i j (f : P' i j), G f = (φ j i).symm f := by
    intro i j f
    have e : f = ∑ x, if h : deg' x = (i, j)
        then b'.repr (f : M') x • (⟨b' x, by simpa [h] using hb' x⟩ : P' i j) else 0 := by
      refine Subtype.ext ?_
      rw [Submodule.coe_sum]
      conv_lhs => rw [← b'.sum_repr (f : M')]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with h
      · rfl
      · rw [not_not.1 (mt ((hmem' i j f).1 f.2 x) h), zero_smul]; rfl
    conv_lhs => rw [← b'.sum_repr (f : M')]
    conv_rhs => rw [e, map_sum, Submodule.coe_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, show G (b' x) = _ from b'.constr_basis ℤ _ x]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ : (deg' x).1 = i ∧ (deg' x).2 = j := by simp [h]
      rw [← Submodule.coe_smul, ← map_smul]
    · rw [not_not.1 (mt ((hmem' i j f).1 f.2 x) h), zero_smul, map_zero]; rfl
  have hGF : G ∘ₗ F = LinearMap.id := b.ext fun x => by
    show G (F (b x)) = b x
    rw [hF _ _ ⟨b x, hb x⟩, hG, LinearEquiv.symm_apply_apply]
  have hFG : F ∘ₗ G = LinearMap.id := b'.ext fun x => by
    show F (G (b' x)) = b' x
    rw [hG _ _ ⟨b' x, hb' x⟩, hF, LinearEquiv.apply_symm_apply]
  refine ⟨LinearEquiv.ofLinearMap F G hFG hGF, fun i j => ?_, fun f => ?_⟩
  · refine le_antisymm ?_ fun g hg => ?_
    · rintro _ ⟨f, hf, rfl⟩
      show F f ∈ P' i j
      rw [hF i j ⟨f, hf⟩]
      exact SetLike.coe_mem _
    · refine ⟨G g, ?_, LinearMap.congr_fun hFG g⟩
      rw [hG i j ⟨g, hg⟩]
      exact SetLike.coe_mem _
  · refine LinearMap.congr_fun (f := F ∘ₗ d) (g := d' ∘ₗ F) (b.ext fun x => ?_) f
    show F (d (b x)) = d' (F (b x))
    rw [hF _ _ ⟨b x, hb x⟩, ← hφ, hF _ _ ⟨d (b x), hP _ _ _ (hb x)⟩]

end StandardForms.OddMutation
