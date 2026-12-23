import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Change.Frame
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Change.WordAutomorphism
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Casson.IntersectionUnique
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Changes of the generators of a marked splitting

Other free generators of the two handlebodies, or other generators of the surface with the same
relator up to conjugation, keep the intersection number. The maps of tuples which they give
multiply every local sign and the orientation of first homology by the same sign.

## Main results

* `Canon.CassonHeegaard.HasIntersectionNumber.changeGenerators`
* `Canon.CassonHeegaard.HasIntersectionNumber.changeMarking`
* `Canon.CassonHeegaard.intersectionNumber_changeGenerators`
* `Canon.CassonHeegaard.intersectionNumber_changeMarking`
-/

noncomputable section

open Matrix Function Set
open scoped ContDiff Topology

namespace Canon.CassonHeegaard

open CharacterVariety (toCoords)

variable {g : ℕ} {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}
  {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)} {n : ℤ}

/-! ### Differentiable extensions -/

/-- A map whose entries extend differentiably at the image of a tuple under a word map has, after
that word map, entries which extend differentiably at the tuple. -/
theorem exists_differentiableAt_comp_wordMap {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    {f : SUTwoTuple μ → SUTwoTuple ι} (a : μ → FreeGroup κ) {u : SUTwoTuple κ}
    (h : ∃ F : (μ → Fin 2 → Fin 2 → ℂ) → ι → Fin 2 → Fin 2 → ℂ,
      DifferentiableAt ℝ F (entries (wordMap a u)) ∧
        ∀ᶠ x in 𝓝 (wordMap a u), F (entries x) = entries (f x)) :
    ∃ F : (κ → Fin 2 → Fin 2 → ℂ) → ι → Fin 2 → Fin 2 → ℂ, DifferentiableAt ℝ F (entries u) ∧
      ∀ᶠ x in 𝓝 u, F (entries x) = entries (f (wordMap a x)) := by
  obtain ⟨F, hF, hFf⟩ := h
  obtain ⟨W, hW, hWa⟩ := exists_contDiff_wordMap a
  rw [← hWa] at hF
  have hFW : DifferentiableAt ℝ (fun e => F (W e)) (entries u) :=
    DifferentiableAt.comp (g := F) (f := W) (entries u) hF (hW.differentiable (by simp) _)
  refine ⟨F ∘ W, hFW, ?_⟩
  filter_upwards [(continuous_wordMap a).continuousAt.eventually hFf] with x hx
  rw [Function.comp_apply, hWa, hx]

/-- A word map after a map whose entries extend differentiably has such entries. -/
theorem exists_differentiableAt_wordMap_comp {ι κ μ : Type*} [Fintype κ] [Fintype ι] [Fintype μ]
    {f : SUTwoTuple κ → SUTwoTuple μ} (v : ι → FreeGroup μ) {u : SUTwoTuple κ}
    (h : ∃ F : (κ → Fin 2 → Fin 2 → ℂ) → μ → Fin 2 → Fin 2 → ℂ,
      DifferentiableAt ℝ F (entries u) ∧ ∀ᶠ x in 𝓝 u, F (entries x) = entries (f x)) :
    ∃ F : (κ → Fin 2 → Fin 2 → ℂ) → ι → Fin 2 → Fin 2 → ℂ, DifferentiableAt ℝ F (entries u) ∧
      ∀ᶠ x in 𝓝 u, F (entries x) = entries (wordMap v (f x)) := by
  obtain ⟨F, hF, hFf⟩ := h
  obtain ⟨W, hW, hWv⟩ := exists_contDiff_wordMap v
  refine ⟨W ∘ F, (hW.differentiable (by simp) _).comp _ hF, hFf.mono fun x hx => ?_⟩
  rw [Function.comp_apply, hx, hWv]

/-! ### First homology -/

/-- The slots in the order of the rows of the matrix of homology. -/
def homologySlot (g : ℕ) : Fin g ⊕ Fin g ≃ Fin g × Fin 2 :=
  finSumFinEquiv.trans ((finCongr (by omega : g + g = g * 2)).trans finProdFinEquiv.symm)

/-- The matrix of homology is made of the exponent sums of the two families of words. -/
theorem homologyMatrix_eq (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) :
    homologyMatrix wU wV = (fromRows (exponentMatrix wU).transpose
      (exponentMatrix wV).transpose).submatrix (homologySlot g).symm id := by
  ext r c
  obtain ⟨x, rfl⟩ := (homologySlot g).surjective r
  have h : finProdFinEquiv (homologySlot g x) =
      finCongr (by omega : g + g = g * 2) (finSumFinEquiv x) :=
    finProdFinEquiv.apply_symm_apply _
  have h' := congrArg (fun t : Fin (g * 2) => (t : ℕ)) h
  simp only [homologyMatrix, Matrix.of_apply, submatrix_apply, Equiv.symm_apply_apply, id]
  rcases x with k | k <;> simp [finProdFinEquiv] at h' <;>
    simp only [fromRows_apply_inl, fromRows_apply_inr, transpose_apply,
      exponentMatrix_apply_eq_exponentSum]
  · rw [dif_pos (by omega)]
    exact congrArg (fun q => exponentSum q _) (Fin.ext (by simp only; omega))
  · rw [dif_neg (by omega)]
    exact congrArg (fun q => exponentSum q _) (Fin.ext (by simp only; omega))

/-- Other free generators multiply the determinant of homology by those of their exponent sums. -/
theorem det_homologyMatrix_changeGenerators (wU wV : Fin g × Fin 2 → FreeGroup (Fin g))
    (a b : Fin g → FreeGroup (Fin g)) :
    (homologyMatrix (fun j => FreeGroup.lift a (wU j)) fun j => FreeGroup.lift b (wV j)).det =
      (exponentMatrix a).det * (exponentMatrix b).det * (homologyMatrix wU wV).det := by
  have h : (homologyMatrix (fun j => FreeGroup.lift a (wU j)) fun j => FreeGroup.lift b (wV j)) =
      (fromBlocks (exponentMatrix a).transpose 0 0 (exponentMatrix b).transpose).submatrix
        (homologySlot g).symm (homologySlot g).symm * homologyMatrix wU wV := by
    rw [homologyMatrix_eq, homologyMatrix_eq wU wV, submatrix_mul_equiv, fromBlocks_mul_fromRows,
      exponentMatrix_lift, exponentMatrix_lift, transpose_mul, transpose_mul]
    simp
  rw [h, det_mul, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_transpose, det_transpose]

/-- Other generators of the surface multiply the determinant of homology by that of their exponent
sums. -/
theorem det_homologyMatrix_changeMarking (wU wV : Fin g × Fin 2 → FreeGroup (Fin g))
    (v : Fin g × Fin 2 → FreeGroup (Fin g × Fin 2)) :
    (homologyMatrix (fun j => FreeGroup.lift wU (v j)) fun j => FreeGroup.lift wV (v j)).det =
      (homologyMatrix wU wV).det * (exponentMatrix v).det := by
  have h : (homologyMatrix (fun j => FreeGroup.lift wU (v j)) fun j => FreeGroup.lift wV (v j)) =
      homologyMatrix wU wV * (exponentMatrix v).transpose := by
    rw [homologyMatrix_eq, homologyMatrix_eq wU wV, exponentMatrix_lift, exponentMatrix_lift,
      transpose_mul, transpose_mul, ← fromRows_mul,
      submatrix_mul _ _ _ id id Function.bijective_id, submatrix_id_id]
  rw [h, det_mul, det_transpose]

/-! ### Signs -/

/-- A nonzero integer of the sign of a real number, as a sign. -/
theorem sign_cases {d : ℝ} {m : ℤ} (h : 0 < d * (m : ℝ)) :
    (m.sign = 1 ∧ 0 < d) ∨ (m.sign = -1 ∧ d < 0) := by
  rcases mul_pos_iff.1 h with ⟨hd, hm⟩ | ⟨hd, hm⟩
  · exact Or.inl ⟨Int.sign_eq_one_of_pos (by exact_mod_cast hm), hd⟩
  · exact Or.inr ⟨Int.sign_eq_neg_one_of_neg (by exact_mod_cast hm), hd⟩

/-- The factor which homology takes cancels that of the signs. -/
theorem sign_mul_sum {α : Type*} (R : Finset α) (s : α → ℤ) {m : ℤ} (hm : m ≠ 0) (d : ℤ) :
    d.sign * ∑ p ∈ R, s p = (d * m).sign * ∑ p ∈ R, m.sign * s p := by
  have h : m.sign * m.sign = 1 := by
    rcases lt_or_gt_of_ne hm with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; rfl
    · rw [Int.sign_eq_one_of_pos h]; rfl
  rw [← Finset.mul_sum, Int.sign_mul, mul_assoc, ← mul_assoc m.sign, h, one_mul]

/-- A word map carries conjugate tuples to conjugate tuples. -/
theorem conjugate_wordMap_eq {ι : Type*} {k : SUTwoGroup} {x y : SUTwoTuple ι}
    (a : ι → FreeGroup ι) (h : conjugate k x = y) :
    conjugate k (wordMap a x) = wordMap a y := by
  rw [← wordMap_conjugate, h]

/-! ### The chain rules -/

/-- The differential of a moved restriction after a change of the free generators. -/
theorem differentialMatrix_isotopy_comp_wordMap (hΦ : IsEquivariantIsotopy Φ)
    (hw : FreeGroup.lift wU (SurfaceWord.orientableWord g) = 1) (a : Fin g → FreeGroup (Fin g))
    {u : SUTwoTuple (Fin g)} (hu : restriction wU (wordMap a u) ∈ surfaceRepresentations g) :
    differentialMatrix (Φ 1 ∘ restriction wU ∘ wordMap a) u =
      differentialMatrix (Φ 1 ∘ restriction wU) (wordMap a u) *
        differentialMatrix (wordMap a) u := by
  ext r ⟨k, l⟩
  obtain ⟨-, -, hv⟩ := velocity_isotopy_restriction hΦ hw hu
    (c := fun t => wordMap a (update u k (u k * oneParameter l t)))
    (by simp [oneParameter_zero]) (hasTangents_wordMap a (hasTangents_update u k l))
  exact congrFun hv r

/-- The differential of a moved restriction followed by a change of the surface generators. -/
theorem differentialMatrix_wordMap_comp_isotopy (hΦ : IsEquivariantIsotopy Φ)
    (hw : FreeGroup.lift wU (SurfaceWord.orientableWord g) = 1)
    (v : Fin g × Fin 2 → FreeGroup (Fin g × Fin 2))
    {u : SUTwoTuple (Fin g)} (hu : restriction wU u ∈ surfaceRepresentations g) :
    differentialMatrix (wordMap v ∘ Φ 1 ∘ restriction wU) u =
      differentialMatrix (wordMap v) (Φ 1 (restriction wU u)) *
        differentialMatrix (Φ 1 ∘ restriction wU) u := by
  ext r ⟨k, l⟩
  obtain ⟨-, hT, -⟩ := velocity_isotopy_restriction hΦ hw hu
    (c := fun t => update u k (u k * oneParameter l t))
    (by simp [oneParameter_zero]) (hasTangents_update u k l)
  exact congrFun (velocity_wordMap v
    (c := fun t => Φ 1 (restriction wU (update u k (u k * oneParameter l t))))
    (by simp [oneParameter_zero]) hT) r

/-! ### Other free generators of the handlebodies -/

/-- Other free generators of the handlebodies keep the intersection number of an isotopy. -/
theorem HasIntersectionNumber.changeGenerators
    (hU : FreeGroup.lift wU (SurfaceWord.orientableWord g) = 1)
    (α β : FreeGroup (Fin g) ≃* FreeGroup (Fin g)) (H : HasIntersectionNumber wU wV Φ n) :
    HasIntersectionNumber (fun j => α (wU j)) (fun j => β (wV j)) Φ n := by
  classical
  obtain ⟨hdet, hΦ, ⟨hsU, hsV⟩, R, s, hR, hex, rfl⟩ := H
  let a := fun i => α (FreeGroup.of i)
  let b := fun i => β (FreeGroup.of i)
  let a' := fun i => α.symm (FreeGroup.of i)
  let b' := fun i => β.symm (FreeGroup.of i)
  have hlift : ∀ γ : FreeGroup (Fin g) ≃* FreeGroup (Fin g),
      FreeGroup.lift (fun i => γ (FreeGroup.of i)) = γ.toMonoidHom :=
    fun γ => FreeGroup.ext_hom _ _ fun i => by simp
  have hwU : (fun j => α (wU j)) = fun j => FreeGroup.lift a (wU j) := by simp [a, hlift]
  have hwV : (fun j => β (wV j)) = fun j => FreeGroup.lift b (wV j) := by simp [b, hlift]
  have ra : restriction (fun j => α (wU j)) = restriction wU ∘ wordMap a := by
    rw [restriction_eq_wordMap, hwU, wordMap_lift]; rfl
  have rb : restriction (fun j => β (wV j)) = restriction wV ∘ wordMap b := by
    rw [restriction_eq_wordMap, hwV, wordMap_lift]; rfl
  have haa : ∀ x, wordMap a' (wordMap a x) = x := congrFun (wordMap_symm_comp α)
  have haa' : ∀ x, wordMap a (wordMap a' x) = x := congrFun (wordMap_symm_comp α.symm)
  have hbb : ∀ x, wordMap b' (wordMap b x) = x := congrFun (wordMap_symm_comp β)
  have hbb' : ∀ x, wordMap b (wordMap b' x) = x := congrFun (wordMap_symm_comp β.symm)
  have hia := isIrreducibleTuple_wordMap_iff α
  have hib := isIrreducibleTuple_wordMap_iff β
  have hma := isUnit_det_exponentMatrix α
  have hmb := isUnit_det_exponentMatrix β
  let m := (exponentMatrix a).det * (exponentMatrix b).det
  have hm : m ≠ 0 := mul_ne_zero hma.ne_zero hmb.ne_zero
  have hdetm : (homologyMatrix (fun j => α (wU j)) fun j => β (wV j)).det =
      (homologyMatrix wU wV).det * m := by
    rw [hwU, hwV, det_homologyMatrix_changeGenerators]
    ring
  let ψ : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → SUTwoTuple (Fin g) × SUTwoTuple (Fin g) :=
    fun p => (wordMap a' p.1, wordMap b' p.2)
  have hψ : ∀ p, (wordMap a (ψ p).1, wordMap b (ψ p).2) = p := fun p => by simp [ψ, haa', hbb']
  have hinj : Injective ψ := fun p q e => by rw [← hψ p, ← hψ q, e]
  refine ⟨hdetm ▸ mul_ne_zero hdet hm, hΦ, ⟨?_, ?_⟩, R.image ψ,
    fun q => m.sign * s (wordMap a q.1, wordMap b q.2), fun q hq => ?_, fun u v hu hv e => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [ra]
    exact hsU ⟨_, (hia u).2 hu, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [rb]
    exact hsV ⟨_, (hib v).2 hv, rfl⟩
  · obtain ⟨⟨p₁, p₂⟩, hp, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨hu, hv, hm', ⟨⟨hfd, hfr, hfD, hfO⟩, hhd, hhr, hhD, hhO⟩, hfs⟩ := hR _ hp
    have hg : 2 ≤ g := by
      by_contra hg
      obtain ⟨i, j, hij⟩ := (isIrreducibleTuple_iff _).1 hu
      exact hij (by rw [Fin.ext (show (i : ℕ) = j by omega)])
    have hsum := congrArg (m.sign * s ·) (hψ (p₁, p₂))
    simp only [hsum]
    obtain ⟨u, rfl⟩ : ∃ u, wordMap a u = p₁ := ⟨_, haa' p₁⟩
    obtain ⟨v, rfl⟩ : ∃ v, wordMap b v = p₂ := ⟨_, hbb' p₂⟩
    simp only [ψ, haa, hbb]
    refine ⟨(hia u).1 hu, (hib v).1 hv, ?_⟩
    have Df : differentialMatrix (Φ 1 ∘ restriction fun j => α (wU j)) u =
        differentialMatrix (Φ 1 ∘ restriction wU) (wordMap a u) *
          differentialMatrix (wordMap a) u := by
      rw [ra]
      exact differentialMatrix_isotopy_comp_wordMap hΦ hU a (hsU ⟨_, hu, rfl⟩)
    have Dh : differentialMatrix (restriction fun j => β (wV j)) v =
        differentialMatrix (restriction wV) (wordMap b v) * differentialMatrix (wordMap b) v := by
      rw [rb]
      exact differentialMatrix_comp wV b v
    have Oa := differentialMatrix_mul_orbitMatrix a u
    have Ob := differentialMatrix_mul_orbitMatrix b v
    have hpa := det_differentialMatrix_mul_pos α u
    have hpb := det_differentialMatrix_mul_pos β v
    have hval : (Φ 1 ∘ restriction fun j => α (wU j)) u =
        (Φ 1 ∘ restriction wU) (wordMap a u) := by simp [ra]
    have hval' : restriction (fun j => β (wV j)) v = restriction wV (wordMap b v) := by simp [rb]
    refine ⟨by rw [hval, hval', hm'], ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [ra]; exact exists_differentiableAt_comp_wordMap a hfd
    · rw [hval]; exact hfr
    · rw [hval, Df, ← Matrix.mul_assoc, hfD, Matrix.zero_mul]
    · rw [hval, Df, Matrix.mul_assoc, Oa, hfO]
    · rw [rb]; exact exists_differentiableAt_comp_wordMap b hhd
    · rw [hval']; exact hhr
    · rw [hval', Dh, ← Matrix.mul_assoc, hhD, Matrix.zero_mul]
    · rw [hval', Dh, Matrix.mul_assoc, Ob, hhO]
    · rw [Df, Dh, hval']
      refine hfs.changeFramings hg (isUnit_iff_ne_zero.2 (left_ne_zero_of_mul hpa.ne'))
        (isUnit_iff_ne_zero.2 (left_ne_zero_of_mul hpb.ne')) Oa Ob (sign_cases ?_)
      have := mul_pos hpa hpb
      rw [mul_mul_mul_comm] at this
      simpa [m, a, b] using this
  · rw [ra, rb] at e
    obtain ⟨p, ⟨hp, k, hk⟩, huniq⟩ := hex _ _ ((hia u).2 hu) ((hib v).2 hv) e
    refine ⟨ψ p, ⟨Finset.mem_image_of_mem _ hp, k, ?_, ?_⟩, ?_⟩
    · exact (conjugate_wordMap_eq a' hk.1).trans (haa u)
    · exact (conjugate_wordMap_eq b' hk.2).trans (hbb v)
    · rintro q ⟨hq, l, hl⟩
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hq
      refine congrArg ψ (huniq p' ⟨hp', l, ?_, ?_⟩)
      · simpa [ψ, haa'] using conjugate_wordMap_eq a hl.1
      · simpa [ψ, hbb'] using conjugate_wordMap_eq b hl.2
  · rw [Finset.sum_image hinj.injOn, hdetm]
    simp only [hψ]
    exact sign_mul_sum R s hm _

/-! ### Other generators of the surface -/

/-- The differential of the relation in new surface generators, where it holds, is the conjugated
one. -/
theorem exists_relatorDifferential_mul (σ : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2))
    {c : FreeGroup (Fin g × Fin 2)}
    (hσ : σ (SurfaceWord.orientableWord g) = c * SurfaceWord.orientableWord g * c⁻¹)
    {x : SUTwoTuple (Fin g × Fin 2)} (hx : relatorValue x = 1) :
    relatorValue (wordMap (fun i => σ (FreeGroup.of i)) x) = 1 ∧
      ∃ U : Matrix (Fin 3) (Fin 3) ℝ, 0 < U.det ∧
        relatorDifferential (wordMap (fun i => σ (FreeGroup.of i)) x) *
          differentialMatrix (wordMap fun i => σ (FreeGroup.of i)) x =
            U * relatorDifferential x := by
  have hl : ∀ y, FreeGroup.lift (wordMap (fun i => σ (FreeGroup.of i)) y)
      (SurfaceWord.orientableWord g) = FreeGroup.lift y c * relatorValue y *
        (FreeGroup.lift y c)⁻¹ := fun y => by
    rw [show FreeGroup.lift (wordMap (fun i => σ (FreeGroup.of i)) y) =
      (FreeGroup.lift y).comp σ.toMonoidHom from FreeGroup.ext_hom _ _ fun i => by simp [wordMap]]
    simp [hσ, relatorValue]
  refine ⟨(hl x).trans (by simp [hx]), adMatrix (FreeGroup.lift x c), det_adMatrix_pos _, ?_⟩
  ext m ⟨k, l⟩
  let γ := fun t => update x k (x k * oneParameter l t)
  have hγ : γ 0 = x := by simp [γ, oneParameter_zero]
  have hvel : ∀ y, ∃ v, HasVelocity (fun t => FreeGroup.lift (γ t) y) v := fun y => by
    obtain ⟨E, -, -, hE⟩ := exists_tangent_update y k l
    exact ⟨toCoords (star (FreeGroup.lift (γ 0) y : Matrix (Fin 2) (Fin 2) ℂ) * E x), by
      unfold HasVelocity
      rw [(hE x).ofCoords_toCoords, ← mul_assoc, CharacterVariety.self_mul_star_suTwo, one_mul]
      exact hE x⟩
  obtain ⟨vc, hvc⟩ := hvel c
  obtain ⟨vr, hvr⟩ := hvel (SurfaceWord.orientableWord g)
  have hcol : ∀ i, relatorDifferential x i (k, l) = vr i := fun i =>
    HasVelocity.velocity_apply (c := fun t (_ : Unit) => relatorValue (γ t)) (a := fun _ => vr)
      (fun _ => hvr) () i
  have h := congrFun (congrFun (differentialMatrix_comp
    (fun _ : Unit => SurfaceWord.orientableWord g) (fun i => σ (FreeGroup.of i)) x) ((), m)) (k, l)
  simp only [Matrix.mul_apply, relatorDifferential_eq] at h ⊢
  refine h.symm.trans ?_
  refine (HasVelocity.velocity_apply
    (c := fun t (_ : Unit) => FreeGroup.lift (wordMap (fun i => σ (FreeGroup.of i)) (γ t))
      (SurfaceWord.orientableWord g)) (a := fun _ => adCoords (FreeGroup.lift x c) vr)
    (fun _ => ?_) () m).trans ?_
  · rw [show (fun t => FreeGroup.lift (wordMap (fun i => σ (FreeGroup.of i)) (γ t))
      (SurfaceWord.orientableWord g)) = fun t => FreeGroup.lift (γ t) c *
        FreeGroup.lift (γ t) (SurfaceWord.orientableWord g) * (FreeGroup.lift (γ t) c)⁻¹ from
      funext fun t => hl (γ t)]
    convert (hvc.mul hvr).mul hvc.inv using 1
    have hx1 : FreeGroup.lift x (SurfaceWord.orientableWord g) = 1 := hx
    simp [hx1, adCoords_one, hγ, map_add]
  · rw [← LinearMap.toMatrix'_mulVec]
    simp only [adMatrix, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← hcol]
      rfl

/-- An equivariant isotopy read in other generators of the surface. -/
theorem IsEquivariantIsotopy.changeMarking (hΦ : IsEquivariantIsotopy Φ)
    (σ : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2)) {c : FreeGroup (Fin g × Fin 2)}
    (hσ : σ (SurfaceWord.orientableWord g) = c * SurfaceWord.orientableWord g * c⁻¹) :
    IsEquivariantIsotopy fun t => wordMap (fun i => σ (FreeGroup.of i)) ∘ Φ t ∘
      wordMap fun i => σ.symm (FreeGroup.of i) := by
  let v := fun i => σ (FreeGroup.of i)
  let v' := fun i => σ.symm (FreeGroup.of i)
  have h₁ : ∀ x, wordMap v' (wordMap v x) = x := congrFun (wordMap_symm_comp σ)
  have h₂ : ∀ x, wordMap v (wordMap v' x) = x := congrFun (wordMap_symm_comp σ.symm)
  have hσ' : σ.symm (SurfaceWord.orientableWord g) =
      (σ.symm c)⁻¹ * SurfaceWord.orientableWord g * (σ.symm c)⁻¹⁻¹ := by
    have := congrArg σ.symm hσ
    simp only [MulEquiv.symm_apply_apply, map_mul, map_inv] at this
    rw [inv_inv]
    conv_rhs => rw [this]
    group
  have hS : ∀ x ∈ surfaceRepresentations g, wordMap v x ∈ surfaceRepresentations g :=
    fun x hx => ⟨(exists_relatorDifferential_mul σ hσ hx.1).1,
      (isIrreducibleTuple_wordMap_iff σ x).2 hx.2⟩
  have hS' : ∀ x ∈ surfaceRepresentations g, wordMap v' x ∈ surfaceRepresentations g :=
    fun x hx => ⟨(exists_relatorDifferential_mul σ.symm hσ' hx.1).1,
      (isIrreducibleTuple_wordMap_iff σ.symm x).2 hx.2⟩
  constructor
  · obtain ⟨F, G, hF, hG, hFG⟩ := hΦ.smooth
    obtain ⟨W, hW, hWu⟩ := exists_contDiff_wordMap v
    obtain ⟨W', hW', hWu'⟩ := exists_contDiff_wordMap v'
    refine ⟨fun t e => W (F t (W' e)), fun t e => W (G t (W' e)),
      hW.comp (hF.comp (contDiff_fst.prodMk (hW'.comp contDiff_snd))),
      hW.comp (hG.comp (contDiff_fst.prodMk (hW'.comp contDiff_snd))), fun t x hx => ?_⟩
    obtain ⟨e₁, e₂⟩ := hFG t _ (hS' x hx)
    refine ⟨by simp only [Function.comp_apply]; rw [hWu', e₁, hWu], ?_⟩
    simp only [Function.comp_apply]
    rw [hWu', h₁, e₂, hWu, h₂]
  · intro t
    refine ⟨fun x hx => hS _ ((hΦ.bijOn t).mapsTo (hS' x hx)), fun x hx y hy e => ?_,
      fun y hy => ?_⟩
    · have e' := congrArg (wordMap v') e
      simp only [Function.comp_apply] at e'
      rw [h₁, h₁] at e'
      rw [← h₂ x, ← h₂ y, (hΦ.bijOn t).injOn (hS' x hx) (hS' y hy) e']
    · obtain ⟨x, hx, e⟩ := (hΦ.bijOn t).surjOn (hS' y hy)
      refine ⟨wordMap v x, hS x hx, ?_⟩
      simp only [Function.comp_apply]
      rw [h₁, e, h₂]
  · intro x hx
    simp only [Function.comp_apply]
    rw [hΦ.zero _ (hS' x hx), h₂]
  · obtain ⟨C, hC, hCc, hfix⟩ := hΦ.compactSupport
    refine ⟨wordMap v '' C, image_subset_iff.2 fun x hx => hS x (hC hx),
      hCc.image (continuous_wordMap v), fun t x hx hxC => ?_⟩
    simp only [Function.comp_apply]
    rw [hfix t _ (hS' x hx) fun h => hxC ⟨_, h, h₂ x⟩, h₂]
  · intro t x hx k
    simp only [Function.comp_apply, wordMap_conjugate]
    rw [hΦ.map_conjugate t _ (hS' x hx) k, wordMap_conjugate]

/-- Other generators of the surface, with the relator kept up to conjugation, keep the intersection
number. -/
theorem HasIntersectionNumber.changeMarking
    (hU : FreeGroup.lift wU (SurfaceWord.orientableWord g) = 1)
    (σ : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2)) {c : FreeGroup (Fin g × Fin 2)}
    (hσ : σ (SurfaceWord.orientableWord g) = c * SurfaceWord.orientableWord g * c⁻¹)
    (H : HasIntersectionNumber wU wV Φ n) :
    HasIntersectionNumber (fun j => FreeGroup.lift wU (σ (FreeGroup.of j)))
      (fun j => FreeGroup.lift wV (σ (FreeGroup.of j)))
      (fun t => wordMap (fun i => σ (FreeGroup.of i)) ∘ Φ t ∘
        wordMap fun i => σ.symm (FreeGroup.of i)) n := by
  classical
  obtain ⟨hdet, hΦ, ⟨hsU, hsV⟩, R, s, hR, hex, rfl⟩ := H
  let v := fun i => σ (FreeGroup.of i)
  let m := (exponentMatrix v).det
  have hm : m ≠ 0 := (isUnit_det_exponentMatrix σ).ne_zero
  have h₁ : ∀ x, wordMap (fun i => σ.symm (FreeGroup.of i)) (wordMap v x) = x :=
    congrFun (wordMap_symm_comp σ)
  have rU : ∀ w : Fin g × Fin 2 → FreeGroup (Fin g),
      restriction (fun j => FreeGroup.lift w (v j)) = wordMap v ∘ restriction w := fun w => by
    rw [restriction_eq_wordMap, wordMap_lift]
    rfl
  let Ψ := fun t => wordMap v ∘ Φ t ∘ wordMap fun i => σ.symm (FreeGroup.of i)
  have hΨU : Ψ 1 ∘ restriction (fun j => FreeGroup.lift wU (v j)) =
      wordMap v ∘ Φ 1 ∘ restriction wU := by
    rw [rU]
    funext u
    simp [Ψ, h₁]
  have hdetm := det_homologyMatrix_changeMarking wU wV v
  refine ⟨hdetm ▸ mul_ne_zero hdet hm, hΦ.changeMarking σ hσ, ⟨?_, ?_⟩, R,
    fun p => m.sign * s p, fun p hp => ?_, fun u v' hu hv e => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [rU]
    exact ⟨(exists_relatorDifferential_mul σ hσ (hsU ⟨u, hu, rfl⟩).1).1,
      (isIrreducibleTuple_wordMap_iff σ _).2 (hsU ⟨u, hu, rfl⟩).2⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [rU]
    exact ⟨(exists_relatorDifferential_mul σ hσ (hsV ⟨u, hu, rfl⟩).1).1,
      (isIrreducibleTuple_wordMap_iff σ _).2 (hsV ⟨u, hu, rfl⟩).2⟩
  · obtain ⟨hu, hv, hm', ⟨⟨hfd, hfr, hfD, hfO⟩, hhd, hhr, hhD, hhO⟩, hfs⟩ := hR p hp
    refine ⟨hu, hv, ?_⟩
    set y := restriction wV p.2 with hy
    have hy' : Φ 1 (restriction wU p.1) = y := hm'
    obtain ⟨hone, U, hU', hRS⟩ := exists_relatorDifferential_mul σ hσ hhr
    have Df : differentialMatrix (Ψ 1 ∘ restriction fun j => FreeGroup.lift wU (v j)) p.1 =
        differentialMatrix (wordMap v) y * differentialMatrix (Φ 1 ∘ restriction wU) p.1 := by
      rw [hΨU, differentialMatrix_wordMap_comp_isotopy hΦ hU v (hsU ⟨_, hu, rfl⟩), hy']
    have Dh : differentialMatrix (restriction fun j => FreeGroup.lift wV (v j)) p.2 =
        differentialMatrix (wordMap v) y * differentialMatrix (restriction wV) p.2 := by
      rw [rU]
      exact differentialMatrix_comp v wV p.2
    have hJ := differentialMatrix_mul_orbitMatrix v y
    have hval : (Ψ 1 ∘ restriction fun j => FreeGroup.lift wU (v j)) p.1 = wordMap v y := by
      rw [hΨU]; simp [hy']
    have hval' : restriction (fun j => FreeGroup.lift wV (v j)) p.2 = wordMap v y := by
      rw [rU]; rfl
    simp only [Function.comp_apply, hy'] at hfD hfO
    refine ⟨hval.trans hval'.symm, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hΨU]; exact exists_differentiableAt_wordMap_comp v hfd
    · rw [hval]; exact hone
    · rw [hval, Df, ← Matrix.mul_assoc, hRS, Matrix.mul_assoc, hfD, Matrix.mul_zero]
    · rw [hval, Df, Matrix.mul_assoc, hfO, hJ]
    · rw [rU]; exact exists_differentiableAt_wordMap_comp v hhd
    · rw [hval']; exact hone
    · rw [hval', Dh, ← Matrix.mul_assoc, hRS, Matrix.mul_assoc, hhD, Matrix.mul_zero]
    · rw [hval', Dh, Matrix.mul_assoc, hhO, hJ]
    · rw [Df, Dh, hval', ← hJ]
      exact hfs.changeSurface hU' hRS (sign_cases (det_differentialMatrix_mul_pos σ y))
  · change (Ψ 1 ∘ restriction fun j => FreeGroup.lift wU (v j)) u =
      restriction (fun j => FreeGroup.lift wV (v j)) v' at e
    rw [hΨU, rU] at e
    refine hex u v' hu hv ?_
    have := congrArg (wordMap fun i => σ.symm (FreeGroup.of i)) e
    simpa [h₁] using this
  · rw [hdetm]
    exact sign_mul_sum R s hm _

/-! ### The numbers -/

/-- Pairs with the same intersection numbers of isotopies have the same intersection number. -/
theorem intersectionNumber_congr {wU' wV' : Fin g × Fin 2 → FreeGroup (Fin g)}
    (h : ∀ n, (∃ Φ, HasIntersectionNumber wU wV Φ n) ↔
      ∃ Φ, HasIntersectionNumber wU' wV' Φ n) :
    intersectionNumber wU wV = intersectionNumber wU' wV' := by
  classical
  have key : ∀ P Q : ℤ → Prop, P = Q → (if h : ∃ n, P n then h.choose else 0) =
      if h : ∃ n, Q n then h.choose else 0 := by
    rintro P Q rfl
    rfl
  exact key _ _ (funext fun n => propext (h n))

/-- The intersection number does not depend on the free generators of the handlebodies. -/
theorem intersectionNumber_changeGenerators
    (hU : FreeGroup.lift wU (SurfaceWord.orientableWord g) = 1)
    (α β : FreeGroup (Fin g) ≃* FreeGroup (Fin g)) :
    intersectionNumber (fun j => α (wU j)) (fun j => β (wV j)) = intersectionNumber wU wV := by
  refine intersectionNumber_congr fun n =>
    ⟨fun ⟨Φ, H⟩ => ⟨Φ, ?_⟩, fun ⟨Φ, H⟩ => ⟨Φ, H.changeGenerators hU α β⟩⟩
  have hrel : ∀ (γ : FreeGroup (Fin g) ≃* FreeGroup (Fin g))
      {w : Fin g × Fin 2 → FreeGroup (Fin g)},
      FreeGroup.lift w (SurfaceWord.orientableWord g) = 1 →
        FreeGroup.lift (fun j => γ (w j)) (SurfaceWord.orientableWord g) = 1 := fun γ w hw => by
    rw [show FreeGroup.lift (fun j => γ (w j)) = γ.toMonoidHom.comp (FreeGroup.lift w) from
      FreeGroup.ext_hom _ _ fun j => by simp]
    simp [hw]
  simpa using H.changeGenerators (hrel α hU) α.symm β.symm

/-- The intersection number does not depend on the generators of the surface, as long as they
have the relator up to conjugation. -/
theorem intersectionNumber_changeMarking
    (hU : FreeGroup.lift wU (SurfaceWord.orientableWord g) = 1)
    (σ : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2)) {c : FreeGroup (Fin g × Fin 2)}
    (hσ : σ (SurfaceWord.orientableWord g) = c * SurfaceWord.orientableWord g * c⁻¹) :
    intersectionNumber (fun j => FreeGroup.lift wU (σ (FreeGroup.of j)))
        (fun j => FreeGroup.lift wV (σ (FreeGroup.of j))) = intersectionNumber wU wV := by
  refine intersectionNumber_congr fun n =>
    ⟨fun ⟨Φ, H⟩ => ?_, fun ⟨Φ, H⟩ => ⟨_, H.changeMarking hU σ hσ⟩⟩
  have hσ' : σ.symm (SurfaceWord.orientableWord g) =
      (σ.symm c)⁻¹ * SurfaceWord.orientableWord g * (σ.symm c)⁻¹⁻¹ := by
    have := congrArg σ.symm hσ
    simp only [MulEquiv.symm_apply_apply, map_mul, map_inv] at this
    rw [inv_inv]
    conv_rhs => rw [this]
    group
  have hl : ∀ w : Fin g × Fin 2 → FreeGroup (Fin g),
      FreeGroup.lift (fun j => FreeGroup.lift w (σ (FreeGroup.of j))) =
        (FreeGroup.lift w).comp σ.toMonoidHom := fun w =>
    FreeGroup.ext_hom _ _ fun j => by simp
  have H' := H.changeMarking (by rw [hl]; simp [hσ, hU]) σ.symm hσ'
  exact ⟨_, by simpa [hl] using H'⟩

end Canon.CassonHeegaard

end
