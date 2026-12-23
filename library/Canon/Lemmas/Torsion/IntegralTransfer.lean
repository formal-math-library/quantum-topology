/-
Transfer of an integral expansion to complexes over fields.
-/
import Canon.Lemmas.Torsion.Expansion
import Canon.Lemmas.Torsion.IntegralExpansion

/-!
# From an integral expansion to expansions over fields

Let `κ : D → D'` be a chain map of based complexes of free abelian groups with sequences `s_i`
of vectors of `D'_i` such that every sequence `κ(d_i) ∂(s_{i+1}) s_i` is a basis of `D'_i`
(an integral expansion, as for the cellular chain complexes of a CW complex and of a
subdivision of its cells of one dimension `k`). Additive maps from `D'` to a based complex `C'`
over a field which carry the basis of `D'` to the basis of `C'` turn the integral expansion into
an expansion over the field, with the same signs as determinants:

* for a change of coefficients, which commutes with the differentials;
* for the twisted complex of a covering, where the lift of integral chains commutes with the
  differentials only in the coordinates of the new basis vectors.

* `Torsion.det_append_eq_of_sub_mem_span`: adding to the last vectors of a basis combinations of
  the first ones does not change the determinant.
* `Torsion.bracket_expansionSeq_of_integral_basis`: the determinants of the transferred
  sequences.
* `Torsion.exists_basis_homologyMap_of_integral`: the map induced on the homology of the real
  complexes carries bases to bases.
* `Torsion.coe_sign_signRefinedTorsion_mul_acyclicTorsion_eq_of_integral`: the product of the
  torsion of the twisted complex with the sign of the sign-refined torsion of the real complex
  is the same for the two pairs of complexes.
-/

open CategoryTheory

namespace Torsion

universe u v w v' w'

/-!
## Determinants
-/

section Columns

variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]

/-- Adding to the last vectors of a basis combinations of the first ones does not change the
determinant: if `a w'` has a non-zero determinant and every `w j - w' j` is a combination of the
vectors of `a`, then `[a w / c] = [a w' / c]`. -/
theorem det_append_eq_of_sub_mem_span {p q : ℕ} (c : Module.Basis (Fin (p + q)) F V)
    (a : Fin p → V) (w w' : Fin q → V) (hdet : c.det (Fin.append a w') ≠ 0)
    (hw : ∀ j, w j - w' j ∈ Submodule.span F (Set.range a)) :
    c.det (Fin.append a w) = c.det (Fin.append a w') := by
  obtain ⟨hli, hsp⟩ := (c.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 hdet)
  let E : Module.Basis (Fin (p + q)) F V := Module.Basis.mk hli hsp.ge
  have hE : ⇑E = Fin.append a w' := Module.Basis.coe_mk hli hsp.ge
  have hcE : c.det = c.det (Fin.append a w') • E.det := by
    have h1 := AlternatingMap.eq_smul_basis_det E c.det
    rwa [hE] at h1
  have ha : a = fun j => E (Fin.castAdd q j) := by
    funext j
    rw [hE, Fin.append_left]
  have hzero : ∀ r ∈ Submodule.span F (Set.range a), ∀ i : Fin q,
      E.repr r (Fin.natAdd p i) = 0 := by
    intro r hr i
    have hrange : Set.range a = E '' Set.range (Fin.castAdd q) := by
      rw [ha, ← Set.range_comp]
      rfl
    rw [hrange, Module.Basis.mem_span_image] at hr
    by_contra hne
    obtain ⟨j, hj⟩ := hr (Finsupp.mem_support_iff.2 hne)
    have := congrArg Fin.val hj
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hone : E.det (Fin.append a w) = 1 := by
    rw [ha, det_append_castAdd]
    have hmat : (Matrix.of fun i j => E.repr (w j) (Fin.natAdd p i)) =
        (1 : Matrix (Fin q) (Fin q) F) := by
      ext i j
      have hwj : w j = E (Fin.natAdd p j) + (w j - w' j) := by
        rw [hE, Fin.append_right]
        abel
      rw [Matrix.of_apply, hwj, map_add, Finsupp.add_apply, hzero _ (hw j) i, add_zero,
        E.repr_self, Finsupp.single_apply, Matrix.one_apply]
      simp only [Fin.natAdd_inj, eq_comm]
    rw [hmat, Matrix.det_one]
  have h2 := congrArg (fun f => f (Fin.append a w)) hcE
  simpa only [AlternatingMap.smul_apply, hone, smul_eq_mul, mul_one] using h2

/-- **Determinants that come from integral bases.** Let `L` be an additive map from a free
abelian group `M` with basis `d'` to a vector space with basis `c'`, carrying `d'` to `c'`, and
let `B` be a sequence of vectors of `M` whose determinant in `d'` is the sign `ε`. If the sequence
`a w` agrees with the image of `B` under `L` up to combinations of the vectors of `a` added to the
vectors of `w`, its determinant in `c'` is `ε`. -/
theorem bracket_append_eq_intCast_det {M : Type*} [AddCommGroup M] [Module ℤ M] {n' p q : ℕ}
    (d' : Module.Basis (Fin n') ℤ M) (c' : Module.Basis (Fin n') F V) (L : M →+ V)
    (hL : ∀ j, L (d' j) = c' j) (B : Fin (p + q) → M) (a : Fin p → V) (w : Fin q → V)
    (ha : ∀ j, a j = L (B (Fin.castAdd q j)))
    (hw : ∀ j, w j - L (B (Fin.natAdd p j)) ∈ Submodule.span F (Set.range a))
    (h : n' = p + q) (ε : ℤˣ) (hε : d'.det (B ∘ Fin.cast h) = ε) :
    bracket c' (Fin.append a w) = ((ε : ℤ) : F) := by
  subst h
  have hbr : bracket c' (Fin.append a w) = c'.det (Fin.append a w) := by
    unfold bracket
    rw [dif_pos rfl]
    rfl
  have hε' : d'.det B = ε := hε
  have key : c'.det (Fin.append a fun j => L (B (Fin.natAdd p j))) = ((ε : ℤ) : F) := by
    have hfun : (Fin.append a fun j => L (B (Fin.natAdd p j))) = fun j => L (B j) := by
      funext j
      induction j using Fin.addCases with
      | left j => rw [Fin.append_left, ha]
      | right j => rw [Fin.append_right]
    rw [hfun, det_addMonoidHom_comp d' c' L hL, hε']
  have hne : c'.det (Fin.append a fun j => L (B (Fin.natAdd p j))) ≠ 0 := by
    rw [key]
    rcases Int.units_eq_one_or ε with h | h <;> rw [h] <;> simp
  rw [hbr, det_append_eq_of_sub_mem_span c' a w _ hne hw, key]


/-- An additive map on a free abelian group that vanishes on a basis is zero. -/
theorem addMonoidHom_eq_zero_of_basis {ι M G : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup G] (b : Module.Basis ι ℤ M) (Φ : M →+ G) (hΦ : ∀ l, Φ (b l) = 0) (x : M) :
    Φ x = 0 := by
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  have h := map_intCast_smul Φ ℤ ℤ (b.repr x l) (b l)
  rw [Int.cast_id] at h
  rw [h, hΦ, smul_zero]

end Columns

/-!
## The transferred expansion
-/

section Transfer

variable {F : Type u} [Field F] {C C' : ChainComplex (ModuleCat.{v} F) ℕ}
  {D D' : ChainComplex (ModuleCat.{w'} ℤ) ℕ} (ι : C ⟶ C') (κ : D ⟶ D') {N N' : ℕ → ℕ}
  (c : ∀ i, Module.Basis (Fin (N i)) F (C.X i)) (c' : ∀ i, Module.Basis (Fin (N' i)) F (C'.X i))
  (d : ∀ i, Module.Basis (Fin (N i)) ℤ (D.X i)) (d' : ∀ i, Module.Basis (Fin (N' i)) ℤ (D'.X i))

/-- **The determinants of an expansion that comes from an integral one.** Let `κ : D → D'` be a
chain map of based complexes of free abelian groups and `s_i` sequences of vectors of `D'_i`
such that the sequence `κ(d_i) ∂(s_{i+1}) s_i` has the determinant `ε = ±1` in the basis `d'_i`.
Let `ι : C → C'` be a chain map of based complexes over a field and `L : D' → C'` additive maps
such that, in degree `i`, `L` carries the basis of `D'_i` to the basis of `C'_i` and `κ(d_i)` to
`ι(c_i)`, and `∂(L s) - L(∂ s)` lies in the image of `ι` for the vectors `s` of `s_{i+1}`. Then
the sequence `ι(c_i) ∂(L s_{i+1}) L(s_i)` has the determinant `ε` in the basis `c'_i`. -/
theorem bracket_expansionSeq_of_integral_basis {σ : ℕ → ℕ} (s : ∀ i, Fin (σ i) → D'.X i)
    (L : ∀ i, D'.X i →+ C'.X i) (i : ℕ) (hL : ∀ j, L i (d' i j) = c' i j)
    (hLκ : ∀ j, L i ((κ.f i).hom (d i j)) = (ι.f i).hom (c i j))
    (hLd : ∀ j, (C'.d (i + 1) i).hom (L (i + 1) (s (i + 1) j)) -
      L i ((D'.d (i + 1) i).hom (s (i + 1) j)) ∈ LinearMap.range (ι.f i).hom)
    (h : N' i = N i + (σ (i + 1) + σ i)) (ε : ℤˣ)
    (hε : (d' i).det (Fin.append (fun j => (κ.f i).hom (d i j))
      (Fin.append (fun j => (D'.d (i + 1) i).hom (s (i + 1) j)) (s i)) ∘ Fin.cast h) = ε) :
    bracket (c' i) (expansionSeq ι c (fun i j => L i (s i j)) i) = ((ε : ℤ) : F) := by
  refine bracket_append_eq_intCast_det (d' i) (c' i) (L i) hL _ _ _
    (fun j => by rw [Fin.append_left, hLκ]) (fun j => ?_) h ε hε
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left, Fin.append_right, Fin.append_left]
    have hrange : LinearMap.range (ι.f i).hom =
        Submodule.span F (Set.range fun j => (ι.f i).hom (c i j)) := by
      rw [LinearMap.range_eq_map, ← (c i).span_eq, Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← hrange]
    exact hLd j
  | right j =>
    rw [Fin.append_right, Fin.append_right, Fin.append_right, sub_self]
    exact Submodule.zero_mem _

end Transfer

/-!
## Change of coefficients
-/

section ChangeCoeff

variable {K : Type w} [Field K] {DR DR' : ChainComplex (ModuleCat.{v'} K) ℕ}
  {D D' : ChainComplex (ModuleCat.{w'} ℤ) ℕ}

/-- The determinant of the sequence `κR(dR_i) ∂(cc' s_{i+1}) cc'(s_i)` of a change of
coefficients `cc'` of an integral expansion. -/
theorem bracket_expansionSeq_changeCoeff
    (κR : DR ⟶ DR') (κ : D ⟶ D') {N σ : ℕ → ℕ}
    (dR : ∀ i, Module.Basis (Fin (N i)) K (DR.X i))
    (dR' : ∀ i, Module.Basis (Fin (N i + (σ (i + 1) + σ i))) K (DR'.X i))
    (d : ∀ i, Module.Basis (Fin (N i)) ℤ (D.X i))
    (d' : ∀ i, Module.Basis (Fin (N i + (σ (i + 1) + σ i))) ℤ (D'.X i))
    (s : ∀ i, Fin (σ i) → D'.X i)
    (cc : ∀ i, D.X i →+ DR.X i) (cc' : ∀ i, D'.X i →+ DR'.X i)
    (hcc : ∀ i j, cc i (d i j) = dR i j) (hcc' : ∀ i l, cc' i (d' i l) = dR' i l)
    (hccκ : ∀ i x, cc' i ((κ.f i).hom x) = (κR.f i).hom (cc i x))
    (hccd : ∀ i x, cc' i ((D'.d (i + 1) i).hom x) = (DR'.d (i + 1) i).hom (cc' (i + 1) x))
    (i : ℕ) (ε : ℤˣ)
    (hε : (d' i).det (Fin.append (fun j => (κ.f i).hom (d i j))
      (Fin.append (fun j => (D'.d (i + 1) i).hom (s (i + 1) j)) (s i))) = ε) :
    bracket (dR' i) (expansionSeq κR dR (fun i j => cc' i (s i j)) i) = ((ε : ℤ) : K) :=
  bracket_expansionSeq_of_integral_basis κR κ dR dR' d d' s cc' i (hcc' i)
    (fun j => by rw [hccκ, hcc])
    (fun j => by rw [hccd, sub_self]; exact Submodule.zero_mem _) rfl ε hε

/-- **The homology of a real complex that comes from an integral expansion.** Let `κ : D → D'`
be a chain map of based complexes of free abelian groups with sequences `s_i` of vectors of
`D'_i`, empty for `i = 0`, such that every sequence `κ(d_i) ∂(s_{i+1}) s_i` is a basis of
`D'_i`, and let `κR : DR → DR'` be a chain map of based complexes over a field which corresponds
to `κ` under additive maps `cc`, `cc'` that carry the bases to the bases and commute with the
differentials. Then `κR` carries every basis of the homology of `DR` to a basis of the homology
of `DR'`. -/
theorem exists_basis_homologyMap_of_integral
    (κR : DR ⟶ DR') (κ : D ⟶ D') {N σ kk : ℕ → ℕ}
    (dR : ∀ i, Module.Basis (Fin (N i)) K (DR.X i))
    (dR' : ∀ i, Module.Basis (Fin (N i + (σ (i + 1) + σ i))) K (DR'.X i))
    (d : ∀ i, Module.Basis (Fin (N i)) ℤ (D.X i))
    (d' : ∀ i, Module.Basis (Fin (N i + (σ (i + 1) + σ i))) ℤ (D'.X i))
    (s : ∀ i, Fin (σ i) → D'.X i) (hσ : σ 0 = 0)
    (hB : ∀ i, IsUnit ((d' i).det (Fin.append (fun j => (κ.f i).hom (d i j))
      (Fin.append (fun j => (D'.d (i + 1) i).hom (s (i + 1) j)) (s i)))))
    (cc : ∀ i, D.X i →+ DR.X i) (cc' : ∀ i, D'.X i →+ DR'.X i)
    (hcc : ∀ i j, cc i (d i j) = dR i j) (hcc' : ∀ i l, cc' i (d' i l) = dR' i l)
    (hccκ : ∀ i x, cc' i ((κ.f i).hom x) = (κR.f i).hom (cc i x))
    (hccd : ∀ i x, cc' i ((D'.d (i + 1) i).hom x) = (DR'.d (i + 1) i).hom (cc' (i + 1) x))
    (h : ∀ i, Module.Basis (Fin (kk i)) K (DR.homology i)) :
    ∃ h' : ∀ i, Module.Basis (Fin (kk i)) K (DR'.homology i),
      ∀ i j, h' i j = (HomologicalComplex.homologyMap κR i).hom (h i j) := by
  refine exists_basis_homologyMap_of_expansion κR dR dR' (fun i j => cc' i (s i j)) hσ
    (fun i => ?_) h
  obtain ⟨ε, hε⟩ := hB i
  rw [bracket_expansionSeq_changeCoeff κR κ dR dR' d d' s cc cc' hcc hcc' hccκ hccd i ε hε.symm]
  rcases Int.units_eq_one_or ε with h1 | h1 <;> rw [h1] <;> simp

end ChangeCoeff

/-!
## The twisted complex and the real complex
-/

section Integral

variable {F : Type u} [Field F] {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {C C' : ChainComplex (ModuleCat.{v} F) ℕ} {DR DR' : ChainComplex (ModuleCat.{v'} K) ℕ}
  {D D' : ChainComplex (ModuleCat.{w'} ℤ) ℕ}

/-- **The torsion and the sign of the sign-refined torsion under an integral expansion.** Let
`κ : D → D'` be a chain map of based complexes of free abelian groups with sequences `s_i` of
vectors of `D'_i`, empty for `i = 0` and `i = k + 1`, such that every sequence
`κ(d_i) ∂(s_{i+1}) s_i` is a basis of `D'_i`. Let `κR : DR → DR'` be a chain map of based
complexes over an ordered field which corresponds to `κ` under additive maps that carry the bases
to the bases and commute with the differentials, and let `ι : C → C'` be a chain map of based
complexes over a field `F`, with bases of the same sizes, such that

* outside the degree `k`, the maps `ι` and `κ` carry the basis vectors to the first basis
  vectors of `C'` and `D'`;
* outside the degree `k`, the coordinates of the differential of `C'` along the other basis
  vectors are the integers of the differential of `D'`;
* in the degree `k`, the coordinates of `ι(c_k)` are the integers of `κ(d_k)`.

If the basis of the homology of `DR'` consists of the images of the vectors of the basis of the
homology of `DR`, then the product of the sign of the sign-refined torsion of `DR'` with the
torsion of `C'` is the product of the sign of the sign-refined torsion of `DR` with the torsion
of `C`. -/
theorem coe_sign_signRefinedTorsion_mul_acyclicTorsion_eq_of_integral
    (ι : C ⟶ C') (κR : DR ⟶ DR') (κ : D ⟶ D') {N σ kk : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (N i)) F (C.X i))
    (c' : ∀ i, Module.Basis (Fin (N i + (σ (i + 1) + σ i))) F (C'.X i))
    (dR : ∀ i, Module.Basis (Fin (N i)) K (DR.X i))
    (dR' : ∀ i, Module.Basis (Fin (N i + (σ (i + 1) + σ i))) K (DR'.X i))
    (d : ∀ i, Module.Basis (Fin (N i)) ℤ (D.X i))
    (d' : ∀ i, Module.Basis (Fin (N i + (σ (i + 1) + σ i))) ℤ (D'.X i))
    (s : ∀ i, Fin (σ i) → D'.X i) (hσ : σ 0 = 0) (k : ℕ) (hσk : σ (k + 1) = 0)
    (hB : ∀ i, IsUnit ((d' i).det (Fin.append (fun j => (κ.f i).hom (d i j))
      (Fin.append (fun j => (D'.d (i + 1) i).hom (s (i + 1) j)) (s i)))))
    (cc : ∀ i, D.X i →+ DR.X i) (cc' : ∀ i, D'.X i →+ DR'.X i)
    (hcc : ∀ i j, cc i (d i j) = dR i j) (hcc' : ∀ i l, cc' i (d' i l) = dR' i l)
    (hccκ : ∀ i x, cc' i ((κ.f i).hom x) = (κR.f i).hom (cc i x))
    (hccd : ∀ i x, cc' i ((D'.d (i + 1) i).hom x) = (DR'.d (i + 1) i).hom (cc' (i + 1) x))
    (hι : ∀ i, i ≠ k → ∀ j, (ι.f i).hom (c i j) = c' i (Fin.castAdd _ j))
    (hκ : ∀ i, i ≠ k → ∀ j, (κ.f i).hom (d i j) = d' i (Fin.castAdd _ j))
    (hrow : ∀ i, i ≠ k → ∀ (l₀ : Fin (N (i + 1) + (σ (i + 1 + 1) + σ (i + 1))))
      (r : Fin (σ (i + 1) + σ i)),
      (c' i).repr ((C'.d (i + 1) i).hom (c' (i + 1) l₀)) (Fin.natAdd (N i) r) =
        (((d' i).repr ((D'.d (i + 1) i).hom (d' (i + 1) l₀)) (Fin.natAdd (N i) r) : ℤ) : F))
    (hk : ∀ j l, (c' k).repr ((ι.f k).hom (c k j)) l =
      (((d' k).repr ((κ.f k).hom (d k j)) l : ℤ) : F))
    (h : ∀ i, Module.Basis (Fin (kk i)) K (DR.homology i))
    (h' : ∀ i, Module.Basis (Fin (kk i)) K (DR'.homology i))
    (hh : ∀ i j, h' i j = (HomologicalComplex.homologyMap κR i).hom (h i j))
    (m : ℕ) (hm : ∀ i, m < i → N i + (σ (i + 1) + σ i) = 0) :
    ((SignType.sign (signRefinedTorsion m DR' dR' h') : SignType) : F) * acyclicTorsion C' c' =
      ((SignType.sign (signRefinedTorsion m DR dR h) : SignType) : F) * acyclicTorsion C c := by
  choose ε hε using fun i => (hB i)
  -- the lift of the integral chains to the complex over `F`
  let L : ∀ i, D'.X i →+ C'.X i := fun i => ((d' i).constr ℤ (c' i)).toAddMonoidHom
  have hL : ∀ i j, L i (d' i j) = c' i j := fun i j => (d' i).constr_basis ℤ (c' i) j
  have hLrepr : ∀ i (y : D'.X i) l, (c' i).repr (L i y) l = (((d' i).repr y l : ℤ) : F) :=
    fun i y l => repr_addMonoidHom_apply (d' i) (c' i) (L i) (hL i) y l
  have hLκ : ∀ i j, L i ((κ.f i).hom (d i j)) = (ι.f i).hom (c i j) := by
    intro i j
    by_cases hi : i = k
    · subst hi
      apply (c' i).repr.injective
      ext l
      rw [hLrepr, hk]
    · rw [hκ i hi, hL, hι i hi]
  have hLd : ∀ i (j : Fin (σ (i + 1))), (C'.d (i + 1) i).hom (L (i + 1) (s (i + 1) j)) -
      L i ((D'.d (i + 1) i).hom (s (i + 1) j)) ∈ LinearMap.range (ι.f i).hom := by
    intro i j
    by_cases hi : i = k
    · subst hi
      exact (Fin.cast hσk j).elim0
    · -- the image of `ι` is spanned by the first basis vectors of `C'_i`
      have hrange : LinearMap.range (ι.f i).hom =
          Submodule.span F ((c' i) '' Set.range (Fin.castAdd (σ (i + 1) + σ i))) := by
        rw [LinearMap.range_eq_map, ← (c i).span_eq, Submodule.map_span, ← Set.range_comp,
          ← Set.range_comp]
        congr 2
        funext j
        exact hι i hi j
      -- the difference `∂ L - L ∂`, as an additive map to the quotient by the image of `ι`
      let Ψ : D'.X (i + 1) →+ C'.X i ⧸ LinearMap.range (ι.f i).hom :=
        (LinearMap.range (ι.f i).hom).mkQ.toAddMonoidHom.comp
          ((C'.d (i + 1) i).hom.toAddMonoidHom.comp (L (i + 1)) -
            (L i).comp (D'.d (i + 1) i).hom.toAddMonoidHom)
      have hΨ : ∀ l₀, Ψ (d' (i + 1) l₀) = 0 := by
        intro l₀
        show (LinearMap.range (ι.f i).hom).mkQ ((C'.d (i + 1) i).hom (L (i + 1) (d' (i + 1) l₀)) -
          L i ((D'.d (i + 1) i).hom (d' (i + 1) l₀))) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hrange,
          Module.Basis.mem_span_image]
        intro l hl
        rw [Finset.mem_coe, Finsupp.mem_support_iff] at hl
        induction l using Fin.addCases with
        | left l => exact ⟨l, rfl⟩
        | right r =>
          exfalso
          apply hl
          rw [map_sub, Finsupp.sub_apply, hL, hrow i hi l₀ r, hLrepr, sub_self]
      have h0 := addMonoidHom_eq_zero_of_basis (d' (i + 1)) Ψ hΨ (s (i + 1) j)
      exact (Submodule.Quotient.mk_eq_zero _).1 h0
  refine coe_sign_signRefinedTorsion_mul_acyclicTorsion_eq_of_expansion ι κR c c' dR dR'
    (fun i j => L i (s i j)) (fun i j => cc' i (s i j)) hσ ε (fun i => ?_) (fun i => ?_)
    h h' hh m hm
  · exact bracket_expansionSeq_of_integral_basis ι κ c c' d d' s L i (hL i) (hLκ i) (hLd i) rfl
      (ε i) (hε i).symm
  · exact bracket_expansionSeq_changeCoeff κR κ dR dR' d d' s cc cc' hcc hcc' hccκ hccd i (ε i)
      (hε i).symm

end Integral

end Torsion
