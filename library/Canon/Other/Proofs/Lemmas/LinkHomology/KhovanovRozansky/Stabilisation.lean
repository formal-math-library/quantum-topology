import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.LevelMap
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.MatrixFactorization.Homotopy
import Mathlib.Tactic.LinearCombination

/-!
# Factorizations that stabilise a module

Let the differential of a factorization lower a grading of its basis by levels `≥ 0` by at most
one, with parity the level mod `2`. Its lowering part `b` squares to zero. When this complex is
exact above level `0`, the factorization is determined up to homotopy by the cokernel of `b` in
level `0`: a map of these modules lifts to a map of factorizations, and two lifts are homotopic.
This is the case for a Koszul factorization whose second column is a regular sequence.

## Main results

* `LevelGrading.exists_hom`: lifting;
* `LevelGrading.isNullHomotopic_of_bottom`: uniqueness up to homotopy.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule

namespace GradedFreeModule

variable {σ : Type} {M N P : GradedFreeModule σ} {ν : M.Index → ℤ} {μ : N.Index → ℤ}

/-- The projection to the vectors of level `l`. -/
def levelProjection (ν : M.Index → ℤ) (l : ℤ) :
    M.Carrier →ₗ[MvPolynomial σ ℚ] M.Carrier :=
  M.basis.constr (MvPolynomial σ ℚ) fun i => if ν i = l then M.basis i else 0

/-- The projection fixes its level. -/
lemma levelProjection_of_mem {x : M.Carrier} {l : ℤ} (hx : x ∈ M.levelPart ν l) :
    levelProjection ν l x = x :=
  apply_eq_of_mem_levelPart (f := levelProjection ν l) (g := LinearMap.id)
    (fun i hi => by simp [levelProjection, hi]) hx

/-- The projection kills the other levels. -/
lemma levelProjection_of_mem_ne {x : M.Carrier} {l l' : ℤ} (hx : x ∈ M.levelPart ν l')
    (h : l' ≠ l) : levelProjection ν l x = 0 :=
  apply_eq_of_mem_levelPart (f := levelProjection ν l) (g := 0)
    (fun i hi => by simp [levelProjection, hi, h]) hx

/-- The projection lands in its level. -/
lemma levelProjection_mem (x : M.Carrier) (l : ℤ) : levelProjection ν l x ∈ M.levelPart ν l := by
  rw [← M.basis.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [levelProjection, Module.Basis.constr_basis]
  split
  · next h => rw [← h]; exact basis_mem_levelPart i
  · exact Submodule.zero_mem _

/-- The component of a composite at a shift written as a sum. -/
lemma levelComponent_comp' {θ : P.Index → ℤ} {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier}
    {h : N.Carrier →ₗ[MvPolynomial σ ℚ] P.Carrier} {s t u : ℤ} (hh : RaisesBy μ θ h t)
    (hf : RaisesBy ν μ f s) (hu : s + t = u) :
    levelComponent ν θ (h ∘ₗ f) u = levelComponent μ θ h t ∘ₗ levelComponent ν μ f s := by
  rw [← hu, levelComponent_comp hh hf]

end GradedFreeModule

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ} {M N P : MatrixFactorization n w}

/-- Adding `1` twice does nothing to a parity. -/
lemma parity_add_one_add_one (a : ZMod 2) : a + 1 + 1 = a := by
  rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide, add_zero]

/-- A grading of the basis by levels in `[0, top]` that agrees with the parity up to an offset and
that the differential lowers by at most one. -/
structure LevelGrading (M : MatrixFactorization n w) where
  /-- The level of a basis vector. -/
  level : M.Index → ℤ
  /-- A bound for the levels. -/
  top : ℤ
  nonneg : ∀ i, 0 ≤ level i
  le_top : ∀ i, level i ≤ top
  /-- The parity of level `0`. -/
  offset : ZMod 2
  parity_eq : ∀ i, M.parity i = (level i : ZMod 2) + offset
  raisesBy_differential :
    RaisesBy (M := M.toGradedFreeModule) (N := M.toGradedFreeModule) level level M.differential (-1)

namespace LevelGrading

variable (G : LevelGrading M) (H : LevelGrading N) (K : LevelGrading P)

/-- The part of the differential that lowers the level by one. -/
def lower : M.Carrier →ₗ[MvPolynomial σ ℚ] M.Carrier :=
  levelComponent (M := M.toGradedFreeModule) (N := M.toGradedFreeModule) G.level G.level
    M.differential (-1)

/-- The lowering part is exact above level `0`. -/
def IsExact : Prop :=
  ∀ l : ℤ, 1 ≤ l → ∀ x ∈ M.levelPart G.level l, G.lower x = 0 →
    ∃ y ∈ M.levelPart G.level (l + 1), G.lower y = x

lemma isHomogeneous_lower :
    IsHomogeneousMap (M := M.toGradedFreeModule) (N := M.toGradedFreeModule) G.lower (n + 1) 1 :=
  M.differential_isHomogeneous.levelComponent _

lemma lower_mem {x : M.Carrier} {l : ℤ} (hx : x ∈ M.levelPart G.level l) :
    G.lower x ∈ M.levelPart G.level (l - 1) := by
  rw [sub_eq_add_neg]
  exact levelComponent_apply_mem hx

lemma eq_zero_of_mem_neg {x : M.Carrier} {l : ℤ} (hx : x ∈ M.levelPart G.level l) (hl : l < 0) :
    x = 0 := by
  apply M.basis.repr.injective
  ext1 i
  rw [map_zero, Finsupp.zero_apply]
  by_contra h
  have := mem_levelPart.1 hx i h
  have := G.nonneg i
  omega

lemma lower_eq_zero_of_level_zero {i : M.Index} (hi : G.level i = 0) :
    G.lower (M.basis i) = 0 :=
  G.eq_zero_of_mem_neg (G.lower_mem (basis_mem_levelPart i)) (by omega)

lemma differential_comp_differential (M : MatrixFactorization n w) :
    M.differential ∘ₗ M.differential = w • LinearMap.id :=
  LinearMap.ext fun v => M.differential_sq v

/-- The lowering part squares to zero. -/
lemma lower_lower (x : M.Carrier) : G.lower (G.lower x) = 0 := by
  have h := levelComponent_comp' G.raisesBy_differential G.raisesBy_differential
    (u := -2) (by norm_num)
  rw [differential_comp_differential, ((raisesBy_id).smul w).levelComponent_eq_zero (by norm_num)]
    at h
  exact (LinearMap.congr_fun h x).symm

/-- The lowering part commutes with the projections to levels. -/
lemma lower_levelProjection (z : M.Carrier) (l : ℤ) :
    G.lower (levelProjection (M := M.toGradedFreeModule) G.level (l + 1) z) =
      levelProjection (M := M.toGradedFreeModule) G.level l (G.lower z) := by
  have hmap : G.lower ∘ₗ levelProjection (M := M.toGradedFreeModule) G.level (l + 1) =
      levelProjection (M := M.toGradedFreeModule) G.level l ∘ₗ G.lower := by
    refine M.basis.ext fun i => ?_
    have hi := G.lower_mem (basis_mem_levelPart (M := M.toGradedFreeModule) (ν := G.level) i)
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      show levelProjection (M := M.toGradedFreeModule) G.level (l + 1) (M.basis i) =
        if G.level i = l + 1 then M.basis i else 0 from Module.Basis.constr_basis _ _ _ _]
    by_cases h : G.level i = l + 1
    · rw [if_pos h]
      rw [show G.level i - 1 = l by omega] at hi
      exact (levelProjection_of_mem hi).symm
    · rw [if_neg h, map_zero]
      exact (levelProjection_of_mem_ne hi (by omega)).symm
  exact LinearMap.congr_fun hmap z

/-- A homogeneous vector of one level in the image of the lowering part is the image of a
homogeneous vector of the next level. -/
lemma exists_preimage {x : M.Carrier} {l D : ℤ} {p : ZMod 2}
    (hl : x ∈ M.levelPart G.level l) (hx : IsHomogeneousVector x D p)
    (hr : x ∈ LinearMap.range G.lower) :
    ∃ y ∈ M.levelPart G.level (l + 1),
      IsHomogeneousVector y (D - (n + 1)) (p + 1) ∧ G.lower y = x := by
  obtain ⟨y, rfl⟩ := hr
  refine ⟨_, vectorPart_mem_levelPart (levelProjection_mem y (l + 1)) (D - (n + 1)) (p + 1),
    isHomogeneousVector_vectorPart _ _ _, ?_⟩
  rw [G.isHomogeneous_lower.apply_vectorPart, G.lower_levelProjection, levelProjection_of_mem hl,
      sub_add_cancel,
    add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide, add_zero, hx.vectorPart_eq,
    if_pos ⟨rfl, rfl⟩]

/-- A map of parity `q` between gradings of one offset has no component of a shift of the other
parity. -/
lemma levelComponent_eq_zero_of_parity (hoff : G.offset = H.offset)
    {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {k : ℤ}
    {q : ZMod 2}
    (hf : IsHomogeneousMap (M := M.toGradedFreeModule) (N := N.toGradedFreeModule) f k q) {s : ℤ}
    (hs : (s : ZMod 2) ≠ q) : levelComponent G.level H.level f s = 0 :=
  linearMap_ext_repr fun i j => by
    classical
    rw [repr_levelComponent, LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
    split_ifs with hj
    · by_contra h0
      obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero h0
      have h1 := (hf i j m hm).1
      rw [H.parity_eq, G.parity_eq, hj, Int.cast_add, hoff] at h1
      exact hs (by linear_combination h1)
    · rfl

variable {G H K}

/-- A map of shift `s` with `b f - t f b = r`, with given values in level `0`, exists when these
values are compatible and the target is exact. -/
lemma exists_solve (hH : H.IsExact) {s k : ℤ} (hs : 0 ≤ s) {q : ZMod 2}
    (t : MvPolynomial σ ℚ) (ht : t = 1 ∨ t = -1) (r F₀ : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier)
    (hr : IsHomogeneousMap (M := M.toGradedFreeModule) (N := N.toGradedFreeModule)
      r (k + (n + 1)) (q + 1))
    (hrl : ∀ i, r (M.basis i) ∈ N.levelPart H.level (G.level i + s - 1))
    (hcyc : ∀ i, H.lower (r (M.basis i)) + t • r (G.lower (M.basis i)) = 0)
    (hF : IsHomogeneousMap (M := M.toGradedFreeModule) (N := N.toGradedFreeModule) F₀ k q)
    (hFl : ∀ i, F₀ (M.basis i) ∈ N.levelPart H.level (G.level i + s))
    (h0 : ∀ i, G.level i = 0 → H.lower (F₀ (M.basis i)) = r (M.basis i))
    (h1 : s = 0 → ∀ i, G.level i = 1 →
      t • F₀ (G.lower (M.basis i)) + r (M.basis i) ∈ LinearMap.range H.lower) :
    ∃ f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier,
      IsHomogeneousMap (M := M.toGradedFreeModule) (N := N.toGradedFreeModule) f k q ∧
      (∀ i, f (M.basis i) ∈ N.levelPart H.level (G.level i + s)) ∧
      (∀ i, G.level i = 0 → f (M.basis i) = F₀ (M.basis i)) ∧
      ∀ i, H.lower (f (M.basis i)) = t • f (G.lower (M.basis i)) + r (M.basis i) := by
  suffices h : ∀ L : ℕ, ∃ f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier,
      IsHomogeneousMap (M := M.toGradedFreeModule) (N := N.toGradedFreeModule) f k q ∧
      (∀ i, f (M.basis i) ∈ N.levelPart H.level (G.level i + s)) ∧
      (∀ i, G.level i = 0 → f (M.basis i) = F₀ (M.basis i)) ∧
      ∀ i, G.level i ≤ L →
        H.lower (f (M.basis i)) = t • f (G.lower (M.basis i)) + r (M.basis i) by
    obtain ⟨f, hf, hfl, hf0, hfe⟩ := h G.top.toNat
    exact ⟨f, hf, hfl, hf0, fun i => hfe i ((G.le_top i).trans (Int.self_le_toNat _))⟩
  intro L
  induction L with
  | zero =>
    refine ⟨F₀, hF, hFl, fun i _ => rfl, fun i hi => ?_⟩
    have hi0 : G.level i = 0 := le_antisymm (by simpa using hi) (G.nonneg i)
    rw [h0 i hi0, G.lower_eq_zero_of_level_zero hi0, map_zero, smul_zero, zero_add]
  | succ L ih =>
    obtain ⟨f, hf, hfl, hf0, hfe⟩ := ih
    have hy : ∀ i, ∃ y, (G.level i ≠ L + 1 → y = f (M.basis i)) ∧
        y ∈ N.levelPart H.level (G.level i + s) ∧
        IsHomogeneousVector (M := N.toGradedFreeModule) y (M.degree i + k) (M.parity i + q) ∧
        (G.level i = L + 1 → H.lower y = t • f (G.lower (M.basis i)) + r (M.basis i)) := by
      intro i
      by_cases hi : G.level i = L + 1
      swap
      · exact ⟨_, fun _ => rfl, hfl i, hf i, fun h => absurd h hi⟩
      set x := t • f (G.lower (M.basis i)) + r (M.basis i) with hx
      have hlow := G.lower_mem (basis_mem_levelPart (ν := G.level) i)
      have hfG : ∀ z ∈ M.levelPart G.level (L : ℤ),
          H.lower (f z) = t • f (G.lower z) + r z := fun z hz =>
        (apply_eq_of_mem_levelPart (f := H.lower ∘ₗ f) (g := t • (f ∘ₗ G.lower) + r)
          (fun j hj => hfe j hj.le) hz :)
      have hxl : x ∈ N.levelPart H.level (G.level i + s - 1) := by
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (hrl i)
        rw [← N.basis.linearCombination_repr (f (G.lower (M.basis i)))]
        refine mem_levelPart.2 fun j hj => ?_
        rw [N.basis.linearCombination_repr] at hj
        rw [← M.basis.linearCombination_repr (G.lower (M.basis i)),
          Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum,
          Finsupp.finsetSum_apply] at hj
        obtain ⟨a, ha, haj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
        rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] at haj
        have := mem_levelPart.1 (hfl a) j (right_ne_zero_of_mul haj)
        have := mem_levelPart.1 hlow a (Finsupp.mem_support_iff.1 ha)
        omega
      have hxh : IsHomogeneousVector (M := N.toGradedFreeModule) x
          (M.degree i + (k + (n + 1))) (M.parity i + (q + 1)) := by
        have hcomp := G.isHomogeneous_lower.comp hf
        rw [show (n + 1 : ℤ) + k = k + (n + 1) by ring,
          show (1 : ZMod 2) + q = q + 1 by ring] at hcomp
        rcases ht with rfl | rfl
        · rw [hx, one_smul]
          exact (hcomp.add hr).isHomogeneousVector_basis i
        · rw [hx, neg_one_smul]
          exact (hcomp.neg.add hr).isHomogeneousVector_basis i
      have hxc : H.lower x = 0 := by
        rw [hx, map_add, map_smul,
          hfG _ (by rw [show (L : ℤ) = G.level i - 1 by omega]; exact hlow),
          G.lower_lower, map_zero, smul_zero, zero_add, add_comm]
        exact hcyc i
      have hxr : x ∈ LinearMap.range H.lower := by
        by_cases hls : G.level i + s - 1 = 0
        · have hi1 : G.level i = 1 := by omega
          have hfF : f (G.lower (M.basis i)) = F₀ (G.lower (M.basis i)) :=
            apply_eq_of_mem_levelPart hf0 (by
              rw [show (0 : ℤ) = G.level i - 1 by omega]; exact hlow)
          rw [hx, hfF]
          exact h1 (by omega) i hi1
        · obtain ⟨y, -, hy⟩ := hH _ (by omega) x hxl hxc
          exact ⟨y, hy⟩
      obtain ⟨y, hyl, hyh, hye⟩ := H.exists_preimage hxl hxh hxr
      refine ⟨y, fun h => absurd hi h, by simpa using hyl, ?_, fun _ => hye⟩
      rw [show M.degree i + (k + (n + 1)) - (n + 1) = M.degree i + k by ring, ← add_assoc,
        parity_add_one_add_one] at hyh
      exact hyh
    choose y hy₁ hy₂ hy₃ hy₄ using hy
    refine ⟨M.basis.constr (MvPolynomial σ ℚ) y, isHomogeneousMap_of_basis fun i => ?_,
      fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [Module.Basis.constr_basis]; exact hy₃ i
    · rw [Module.Basis.constr_basis]; exact hy₂ i
    · rw [Module.Basis.constr_basis, hy₁ i (by omega)]; exact hf0 i hi
    · have hlow := G.lower_mem (basis_mem_levelPart (ν := G.level) i)
      have hagree : M.basis.constr (MvPolynomial σ ℚ) y (G.lower (M.basis i)) =
          f (G.lower (M.basis i)) := apply_eq_of_mem_levelPart (fun j hj => by
            rw [Module.Basis.constr_basis, hy₁ j (by omega)]) hlow
      rw [Module.Basis.constr_basis, hagree]
      by_cases hiL : G.level i = L + 1
      · exact hy₄ i hiL
      · rw [hy₁ i hiL]; exact hfe i (by omega)

/-- A map of the cokernels in level `0` lifts to a map of factorizations. -/
theorem exists_hom (hoff : G.offset = H.offset) (hH : H.IsExact)
    (F₀ : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier)
    (hF : IsHomogeneousMap (M := M.toGradedFreeModule) (N := N.toGradedFreeModule) F₀ 0 0)
    (hFl : ∀ i, G.level i = 0 → F₀ (M.basis i) ∈ N.levelPart H.level 0)
    (hF1 : ∀ i, G.level i = 1 → F₀ (G.lower (M.basis i)) ∈ LinearMap.range H.lower) :
    ∃ f : M ⟶ N, RaisesBy G.level H.level f.1 0 ∧
      ∀ i, G.level i = 0 → levelComponent G.level H.level f.1 0 (M.basis i) = F₀ (M.basis i) := by
  set F₁ := levelComponent G.level H.level F₀ 0
  have hF₁0 : ∀ i, G.level i = 0 → F₁ (M.basis i) = F₀ (M.basis i) := fun i hi => by
    apply N.basis.repr.injective
    ext1 j
    classical
    rw [repr_levelComponent]
    by_cases h : N.basis.repr (F₀ (M.basis i)) j = 0
    · rw [h, ite_self]
    · rw [if_pos (by rw [mem_levelPart.1 (hFl i hi) j h, hi, add_zero])]
  obtain ⟨F, hFh, hFs, hF0, hFe⟩ := exists_solve (G := G) hH (s := 0) (k := 0) (q := 0) le_rfl
    1 (Or.inl rfl) 0 F₁ (isHomogeneousMap_zero _ _) (fun i => Submodule.zero_mem _) (fun i => by
      simp) (hF.levelComponent _) (fun i => levelComponent_apply_mem (basis_mem_levelPart i))
    (fun i hi => by
      rw [LinearMap.zero_apply]
      exact H.eq_zero_of_mem_neg (H.lower_mem (levelComponent_apply_mem (basis_mem_levelPart i)))
        (by omega))
    (fun _ i hi => by
      have h := G.lower_mem (basis_mem_levelPart (ν := G.level) i)
      rw [hi, sub_self] at h
      rw [apply_eq_of_mem_levelPart hF₁0 h, LinearMap.zero_apply, one_smul, add_zero]
      exact hF1 i hi)
  have hFr : RaisesBy G.level H.level F 0 := fun i j h => by
    rw [mem_levelPart.1 (hFs i) j h]
  have hFc : levelComponent G.level H.level F 0 = F := linearMap_ext_repr fun i j => by
    classical
    rw [repr_levelComponent]
    by_cases h : N.basis.repr (F (M.basis i)) j = 0
    · rw [h, ite_self]
    · rw [if_pos (mem_levelPart.1 (hFs i) j h)]
  suffices h : ∀ s : ℕ, ∃ f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier,
      IsHomogeneousMap (M := M.toGradedFreeModule) (N := N.toGradedFreeModule) f 0 0 ∧
      RaisesBy G.level H.level f 0 ∧ levelComponent G.level H.level f 0 = F ∧
      RaisesBy G.level H.level (N.differential ∘ₗ f - f ∘ₗ M.differential) s by
    obtain ⟨f, hfh, hfr, hfc, hfd⟩ := h (H.top.toNat + 1)
    refine ⟨⟨f, hfh, sub_eq_zero.1 (hfd.eq_zero (lo := 0) G.nonneg H.le_top (by omega))⟩, hfr,
      fun i hi => ?_⟩
    show levelComponent G.level H.level f 0 (M.basis i) = _
    rw [hfc, hF0 i hi, hF₁0 i hi]
  intro s
  induction s with
  | zero =>
    refine ⟨F, hFh, hFr, hFc, ?_⟩
    have h1 := (H.raisesBy_differential.comp hFr).mono (t := -1) (by norm_num)
    have h2 := (hFr.comp G.raisesBy_differential).mono (t := -1) (by norm_num)
    refine (h1.sub h2).succ ?_
    rw [levelComponent_sub, levelComponent_comp' H.raisesBy_differential hFr (zero_add _),
      levelComponent_comp' hFr G.raisesBy_differential (add_zero _), hFc]
    refine M.basis.ext fun i => ?_
    show H.lower (F (M.basis i)) - F (G.lower (M.basis i)) = 0
    rw [hFe i, one_smul, LinearMap.zero_apply, add_zero, sub_self]
  | succ s ih =>
    obtain ⟨f, hfh, hfr, hfc, hfd⟩ := ih
    set D := N.differential ∘ₗ f - f ∘ₗ M.differential with hD
    have hDh : IsHomogeneousMap (M := M.toGradedFreeModule) (N := N.toGradedFreeModule)
        D (n + 1) 1 := by
      have h1 := hfh.comp N.differential_isHomogeneous
      have h2 := M.differential_isHomogeneous.comp hfh
      rw [zero_add, zero_add] at h1
      rw [add_zero, add_zero] at h2
      rw [hD, sub_eq_add_neg]
      exact h1.add h2.neg
    set δ := levelComponent G.level H.level D s with hδ
    have hδh : IsHomogeneousMap (M := M.toGradedFreeModule) (N := N.toGradedFreeModule)
        δ (n + 1) 1 := hDh.levelComponent _
    have hcyc : ∀ x, H.lower (δ x) + δ (G.lower x) = 0 := by
      have hzero : N.differential ∘ₗ D + D ∘ₗ M.differential = 0 := by
        refine LinearMap.ext fun v => ?_
        simp only [hD, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_sub,
          N.differential_sq, M.differential_sq, map_smul, LinearMap.zero_apply]
        abel
      have h := congrArg (fun g => levelComponent G.level H.level g ((s : ℤ) - 1)) hzero
      simp only [levelComponent_add] at h
      rw [levelComponent_comp' H.raisesBy_differential hfd (by ring),
        levelComponent_comp' hfd G.raisesBy_differential (by ring),
        (raisesBy_zero (s : ℤ)).levelComponent_eq_zero (by omega)] at h
      exact fun x => LinearMap.congr_fun h x
    have hy : ∀ i, ∃ y, y ∈ N.levelPart H.level (G.level i + ((s : ℤ) + 1)) ∧
        IsHomogeneousVector (M := N.toGradedFreeModule) y (M.degree i + 0) (M.parity i + 0) ∧
        (G.level i = 0 → H.lower y = -δ (M.basis i)) := by
      intro i
      by_cases hi : G.level i = 0
      swap
      · exact ⟨0, Submodule.zero_mem _, isHomogeneousVector_zero _ _, fun h => absurd h hi⟩
      have hx : δ (M.basis i) ∈ N.levelPart H.level s := by
        simpa [hi] using levelComponent_apply_mem (f := D) (s := (s : ℤ))
          (basis_mem_levelPart (ν := G.level) i)
      have hxr : δ (M.basis i) ∈ LinearMap.range H.lower := by
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · rw [hδ, G.levelComponent_eq_zero_of_parity H hoff hDh (by norm_num), LinearMap.zero_apply]
          exact Submodule.zero_mem _
        · have hc := hcyc (M.basis i)
          rw [G.lower_eq_zero_of_level_zero hi, map_zero, add_zero] at hc
          obtain ⟨y, -, hy⟩ := hH _ (by omega) _ hx hc
          exact ⟨y, hy⟩
      obtain ⟨y, hyl, hyh, hye⟩ := H.exists_preimage (l := (s : ℤ)) (x := -δ (M.basis i))
        (Submodule.neg_mem _ hx) (hδh.neg.isHomogeneousVector_basis i) (Submodule.neg_mem _ hxr)
      refine ⟨y, by simpa [hi] using hyl, ?_, fun _ => hye⟩
      rw [show M.degree i + ((n : ℤ) + 1) - (n + 1) = M.degree i + 0 by ring,
        parity_add_one_add_one, ← add_zero (M.parity i)] at hyh
      exact hyh
    choose y hy₁ hy₂ hy₃ using hy
    obtain ⟨c, hch, hcs, -, hce⟩ := exists_solve (G := G) hH (s := (s : ℤ) + 1) (k := 0) (q := 0)
      (by omega) 1 (Or.inl rfl) (-δ) (M.basis.constr (MvPolynomial σ ℚ) y)
      (by simpa using hδh.neg) (fun i => by
        rw [show G.level i + ((s : ℤ) + 1) - 1 = G.level i + s by ring]
        exact Submodule.neg_mem _ (levelComponent_apply_mem (basis_mem_levelPart i)))
      (fun i => by
        have := hcyc (M.basis i)
        simp only [LinearMap.neg_apply, map_neg, one_smul, ← neg_add, this, neg_zero])
      (isHomogeneousMap_of_basis fun i => by rw [Module.Basis.constr_basis]; exact hy₂ i)
      (fun i => by rw [Module.Basis.constr_basis]; exact hy₁ i)
      (fun i hi => by rw [Module.Basis.constr_basis]; exact hy₃ i hi) (fun h => by omega)
    have hcr : RaisesBy G.level H.level c ((s : ℤ) + 1) := fun i j h =>
      (mem_levelPart.1 (hcs i) j h).ge
    have hcc : levelComponent G.level H.level c ((s : ℤ) + 1) = c :=
      linearMap_ext_repr fun i j => by
        classical
        rw [repr_levelComponent]
        by_cases h : N.basis.repr (c (M.basis i)) j = 0
        · rw [h, ite_self]
        · rw [if_pos (mem_levelPart.1 (hcs i) j h)]
    refine ⟨f + c, hfh.add hch, hfr.add (hcr.mono (by omega)), ?_, ?_⟩
    · rw [levelComponent_add, hfc, hcr.levelComponent_eq_zero (by omega), add_zero]
    have hD' : N.differential ∘ₗ (f + c) - (f + c) ∘ₗ M.differential =
        D + (N.differential ∘ₗ c - c ∘ₗ M.differential) := by
      rw [hD, LinearMap.comp_add, LinearMap.add_comp]
      abel
    rw [hD', Nat.cast_add, Nat.cast_one]
    have h1 := (H.raisesBy_differential.comp hcr).mono (t := (s : ℤ)) (by omega)
    have h2 := (hcr.comp G.raisesBy_differential).mono (t := (s : ℤ)) (by omega)
    refine (hfd.add (h1.sub h2)).succ ?_
    rw [levelComponent_add, ← hδ, levelComponent_sub,
      levelComponent_comp' H.raisesBy_differential hcr (by ring),
      levelComponent_comp' hcr G.raisesBy_differential (by ring), hcc]
    refine M.basis.ext fun i => ?_
    show δ (M.basis i) + (H.lower (c (M.basis i)) - c (G.lower (M.basis i))) = 0
    rw [hce i, one_smul, LinearMap.neg_apply]
    abel

/-- A map of factorizations whose part in level `0` takes values in the image of `b` is
null-homotopic. -/
theorem isNullHomotopic_of_bottom (hH : H.IsExact) (f : M ⟶ N)
    (hr : RaisesBy G.level H.level f.1 0)
    (h0 : ∀ i, G.level i = 0 →
      levelComponent G.level H.level f.1 0 (M.basis i) ∈ LinearMap.range H.lower) :
    IsNullHomotopic f := by
  suffices h : ∀ s : ℕ, ∃ g : M ⟶ N, RaisesBy G.level H.level g.1 s ∧
      (s = 0 → g = f) ∧ IsNullHomotopic (f - g) by
    obtain ⟨g, hg, -, hfg⟩ := h (H.top.toNat + 1)
    have hg0 : g = 0 := MatrixFactorization.hom_ext
      ((hg.eq_zero (lo := 0) G.nonneg H.le_top (by omega)).trans rfl)
    rwa [hg0, sub_zero] at hfg
  intro s
  induction s with
  | zero => exact ⟨f, hr, fun _ => rfl, by rw [sub_self]; exact isNullHomotopic_zero M N⟩
  | succ s ih =>
    obtain ⟨g, hg, hgf, hfg⟩ := ih
    set δ := levelComponent G.level H.level g.1 s with hδ
    have hδh : IsHomogeneousMap (M := M.toGradedFreeModule) (N := N.toGradedFreeModule) δ 0 0 :=
      g.2.1.levelComponent _
    have hcyc : ∀ x, H.lower (δ x) = δ (G.lower x) := by
      have h := congrArg (fun g => levelComponent G.level H.level g ((s : ℤ) - 1)) g.2.2
      rw [levelComponent_comp' H.raisesBy_differential hg (by ring),
        levelComponent_comp' hg G.raisesBy_differential (by ring)] at h
      exact fun x => LinearMap.congr_fun h x
    have hy : ∀ i, ∃ y, y ∈ N.levelPart H.level (G.level i + ((s : ℤ) + 1)) ∧
        IsHomogeneousVector (M := N.toGradedFreeModule) y (M.degree i + -(n + 1 : ℤ))
          (M.parity i + 1) ∧
        (G.level i = 0 → H.lower y = δ (M.basis i)) := by
      intro i
      by_cases hi : G.level i = 0
      swap
      · exact ⟨0, Submodule.zero_mem _, isHomogeneousVector_zero _ _, fun h => absurd h hi⟩
      have hx : δ (M.basis i) ∈ N.levelPart H.level s := by
        simpa [hi] using levelComponent_apply_mem (f := g.1) (s := (s : ℤ))
          (basis_mem_levelPart (ν := G.level) i)
      have hxr : δ (M.basis i) ∈ LinearMap.range H.lower := by
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · rw [hδ, hgf rfl]
          exact h0 i hi
        · have hc := hcyc (M.basis i)
          rw [G.lower_eq_zero_of_level_zero hi, map_zero] at hc
          obtain ⟨y, -, hy⟩ := hH _ (by omega) _ hx hc
          exact ⟨y, hy⟩
      obtain ⟨y, hyl, hyh, hye⟩ := H.exists_preimage (l := (s : ℤ)) hx
        (hδh.isHomogeneousVector_basis i) hxr
      refine ⟨y, by simpa [hi] using hyl, ?_, fun _ => hye⟩
      simpa [sub_eq_add_neg] using hyh
    choose y hy₁ hy₂ hy₃ using hy
    obtain ⟨c, hch, hcs, -, hce⟩ := exists_solve (G := G) hH (s := (s : ℤ) + 1)
      (k := -(n + 1 : ℤ)) (q := 1) (by omega) (-1) (Or.inr rfl) δ
      (M.basis.constr (MvPolynomial σ ℚ) y)
      (by rw [neg_add_cancel, show (1 : ZMod 2) + 1 = 0 from by decide]; exact hδh) (fun i => by
        rw [show G.level i + ((s : ℤ) + 1) - 1 = G.level i + s by ring]
        exact levelComponent_apply_mem (basis_mem_levelPart i))
      (fun i => by rw [hcyc, neg_one_smul, add_neg_cancel])
      (isHomogeneousMap_of_basis fun i => by rw [Module.Basis.constr_basis]; exact hy₂ i)
      (fun i => by rw [Module.Basis.constr_basis]; exact hy₁ i)
      (fun i hi => by rw [Module.Basis.constr_basis]; exact hy₃ i hi) (fun h => by omega)
    have hcr : RaisesBy G.level H.level c ((s : ℤ) + 1) := fun i j h =>
      (mem_levelPart.1 (hcs i) j h).ge
    have hcc : levelComponent G.level H.level c ((s : ℤ) + 1) = c :=
      linearMap_ext_repr fun i j => by
        classical
        rw [repr_levelComponent]
        by_cases h : N.basis.repr (c (M.basis i)) j = 0
        · rw [h, ite_self]
        · rw [if_pos (mem_levelPart.1 (hcs i) j h)]
    have hhom : IsHomogeneousMap (M := M.toGradedFreeModule) (N := N.toGradedFreeModule)
        (N.differential ∘ₗ c + c ∘ₗ M.differential) 0 0 := by
      have h1 := hch.comp N.differential_isHomogeneous
      have h2 := M.differential_isHomogeneous.comp hch
      rw [neg_add_cancel, show (1 : ZMod 2) + 1 = 0 from by decide] at h1
      rw [add_neg_cancel, show (1 : ZMod 2) + 1 = 0 from by decide] at h2
      exact h1.add h2
    let e : M ⟶ N := ⟨N.differential ∘ₗ c + c ∘ₗ M.differential, hhom, by
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, N.differential_sq,
        M.differential_sq, map_smul]
      abel⟩
    refine ⟨g - e, ?_, fun h => absurd h s.succ_ne_zero, ?_⟩
    · have h1 := (H.raisesBy_differential.comp hcr).mono (t := (s : ℤ)) (by omega)
      have h2 := (hcr.comp G.raisesBy_differential).mono (t := (s : ℤ)) (by omega)
      rw [Nat.cast_add, Nat.cast_one]
      show RaisesBy G.level H.level (g.1 - (N.differential ∘ₗ c + c ∘ₗ M.differential)) _
      refine (hg.sub (h1.add h2)).succ ?_
      rw [levelComponent_sub, levelComponent_add,
        levelComponent_comp' H.raisesBy_differential hcr (by ring),
        levelComponent_comp' hcr G.raisesBy_differential (by ring), hcc, ← hδ]
      refine M.basis.ext fun i => ?_
      show δ (M.basis i) - (H.lower (c (M.basis i)) + c (G.lower (M.basis i))) = 0
      rw [hce i, neg_one_smul]
      abel
    · rw [show f - (g - e) = (f - g) + e by abel]
      exact hfg.add ⟨c, hch, rfl⟩

end LevelGrading

end MatrixFactorization

end Canon.LinkHomology.KhovanovRozansky
