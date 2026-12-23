/-
The braids span the endomorphisms of the tensor powers of the vector object.
-/
import Canon.Lemmas.KazhdanWenzl.PowerRight
import Canon.Homfly.YoungIdempotent
import Canon.Lemmas.Hecke.Basic
import Canon.Lemmas.VerlindeSL.AlcovePieri
import Canon.Lemmas.VerlindeSL.SkeinRelations

/-!
# The braids span the endomorphisms of the tensor powers of the vector object

Let `q ^ 2` have order `l > n ≥ 2`.  The image of the Hecke algebra in the endomorphisms of the
tensor powers of the vector object of `Ver q n` contains the idempotents of all paths of alcove
diagrams and connects any two predecessors of a diagram, so it is everything.  The generators
act by multiples of the crossings, so the braids span these endomorphisms.

* `VerlindeSL.Ver.wordEnd_heckeEnd_surjective`: the Hecke algebra maps onto.
* `VerlindeSL.Ver.adjoin_ePlace_braiding_eq_top`: the crossings generate.
* `VerlindeSL.Ver.braidSumEnd_surjective`: the combinations of braids fill the endomorphisms of
  the powers bracketed to the right.
-/

open CategoryTheory MonoidalCategory QuantumGroup KazhdanWenzl

namespace VerlindeSL

variable {q x : ℂˣ} {n : ℕ}

/-- **The Hecke algebra maps onto the endomorphisms of the tensor powers of the vector object**,
for every `l > n`. -/
theorem Ver.wordEnd_heckeEnd_surjective (hn : 2 ≤ n) (hnl : n < orderOf (q ^ 2)) (m : ℕ) :
    Function.Surjective ((Ver.wordEnd q n m).comp (OqSL.heckeEnd q n m)) := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, orderOf (q ^ 2) = l := ⟨_, rfl⟩
  rw [hl] at hnl
  obtain ⟨P, -, hP, -⟩ := Ver.exists_alcovePieri_idem q n hn hl hnl
  rw [← AlgHom.range_eq_top]
  refine P.subalgebra_eq_top (fun m => ((Ver.wordEnd q n m).comp (OqSL.heckeEnd q n m)).range)
    (fun m f hf => ?_) (fun m μ s => ?_) (fun m ν μ μ' hμ => ?_) m
  · obtain ⟨y, rfl⟩ := hf
    exact ⟨_, Ver.wordEnd_heckeEnd_incl q n m y⟩
  · rw [hP]
    exact ⟨alcoveElt q n l m μ s, rfl⟩
  · have hμ' : μ.1 ≠ μ'.1 := fun h => hμ (Subtype.ext h)
    cases m with
    | zero =>
      exact absurd ((Alc.eq_colLabel_zero hnl _).trans (Alc.eq_colLabel_zero hnl _).symm) hμ'
    | succ m =>
      obtain ⟨κ, h₁, h₁'⟩ := Alc.exists_edge_edge_of_ne μ.2 μ'.2 hμ'
      obtain ⟨r⟩ := Alc.nonempty_pieriPath (n := n) (l := l) hn hnl m κ
      obtain ⟨γ, hγ, hsw⟩ :=
        exists_alcoveIdem_swap hn hl hnl m κ μ.1 μ'.1 ν h₁ μ.2 h₁' μ'.2 hμ' r
      refine ⟨⟨⟨κ, h₁⟩, r⟩, ⟨⟨κ, h₁'⟩, r⟩, Ver.wordEnd q n (m + 2) (OqSL.heckeEnd q n (m + 2)
        (HeckeAlgebraB.T _ _ (n := m + 2) ⟨m, Nat.lt_succ_self m⟩)), ⟨_, rfl⟩, fun h0 => ?_⟩
      have hcomp : ∀ f g : End (OqSL.wordComodule q n (m + 2)), Ver.wordEnd q n (m + 2) (f ≫ g) =
          Ver.wordEnd q n (m + 2) f ≫ Ver.wordEnd q n (m + 2) g := fun f g => map_mul _ g f
      have h1 := congrArg (Ver.wordEnd q n (m + 2)) hsw
      rw [hcomp, hcomp, hcomp, hcomp, map_smul] at h1
      have key : ∀ {A B : (Ver q n).1} (ea eb T : A ⟶ A) (p : A ⟶ B) (i : B ⟶ A)
          (p' : A ⟶ B) (i' : B ⟶ A), p ≫ i = ea → p' ≫ i' = eb → i ≫ T ≫ p' = 0 →
            ∀ S : A ⟶ A, ea ≫ T ≫ eb ≫ S = 0 := by
        intro A B ea eb T p i p' i' hea heb hz S
        rw [← hea, ← heb, show (p ≫ i) ≫ T ≫ (p' ≫ i') ≫ S = p ≫ (i ≫ T ≫ p') ≫ i' ≫ S by
          simp only [Category.assoc], hz, Limits.zero_comp, Limits.comp_zero]
      have h2 := (key _ _ _ _ _ _ _ (hP (m + 2) ν ⟨μ, ⟨⟨κ, h₁⟩, r⟩⟩)
        (hP (m + 2) ν ⟨μ', ⟨⟨κ, h₁'⟩, r⟩⟩) h0 _).symm.trans h1
      exact map_ne_zero_of_isRankOne (Ver.wordEnd q n (m + 2)) (Ver.wordEnd_eq_zero_iff q n _)
        (isRankOne_alcoveIdem hn hl hnl _ ν _)
        ((smul_eq_zero.1 h2.symm).resolve_left hγ)

variable (hc : (x : ℂ) ^ n * (q : ℂ) = 1)

/-- **The crossings generate the endomorphisms of a tensor power of the vector object.** -/
theorem Ver.adjoin_ePlace_braiding_eq_top (hn : 2 ≤ n) (hnl : n < orderOf (q ^ 2)) (m : ℕ) :
    let _ := Ver.braided hc
    Algebra.adjoin ℂ (Set.range fun i : Fin (m - 1) =>
      End.of (ePlace (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).hom m i)) = ⊤ := by
  intro _
  have h1 : 1 + (q : ℂ) ^ 2 ≠ 0 := one_add_sq_ne_zero_of_orderOf rfl (by omega)
  let W : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m →ₐ[ℂ]
      End (lpow (Ver.vectorObj q n) m) := (Ver.wordEnd q n m).comp (OqSL.heckeEnd q n m)
  have hW : Function.Surjective W := Ver.wordEnd_heckeEnd_surjective hn hnl m
  rw [eq_top_iff, ← (AlgHom.range_eq_top W).2 hW, ← Algebra.map_top,
    ← HeckeAlgebraB.adjoin_range_T, AlgHom.map_adjoin]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  have ha : (x : ℂ) * (↑q⁻¹ : ℂ) ≠ 0 := mul_ne_zero x.ne_zero (Units.ne_zero _)
  have h2 : End.of (ePlace (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).hom m i) =
      ((x : ℂ) * (↑q⁻¹ : ℂ)) • W (HeckeAlgebraB.T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i) :=
    Ver.ePlace_braiding hc h1 (show (i : ℕ) + 2 ≤ m by omega)
  rw [SetLike.mem_coe, ← (inv_smul_eq_iff₀ ha).2 h2]
  exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _

/-- **The combinations of braids fill the endomorphisms of a tensor power of the vector
object.** -/
theorem Ver.braidSumEnd_surjective (hn : 2 ≤ n) (hnl : n < orderOf (q ^ 2)) (m : ℕ) :
    let _ := Ver.braided hc
    Function.Surjective (Homfly.braidSumEnd ℂ (Ver.vectorObj q n) m) := by
  intro _
  let X := Ver.vectorObj q n
  have key : ∀ g : End (lpow X m), endConjAlgEquiv ℂ (rightPowIso X m) g ∈
      (Homfly.braidSumEnd ℂ X m).range := by
    intro g
    have hg : g ∈ (⊤ : Subalgebra ℂ (End (lpow X m))) := Algebra.mem_top
    rw [← Ver.adjoin_ePlace_braiding_eq_top hc hn hnl m] at hg
    refine (Algebra.adjoin_le (S := ((Homfly.braidSumEnd ℂ X m).range).comap
      (endConjAlgEquiv ℂ (rightPowIso X m)).toAlgHom) ?_) hg
    rintro _ ⟨i, rfl⟩
    cases m with
    | zero => exact i.elim0
    | succ m =>
      refine ⟨MonoidAlgebra.single (Braid.BraidGroup.σ (n := m + 1) i) 1, ?_⟩
      refine ((MonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)).trans ?_
      change (BraidRep.rep X (m + 1) (Braid.BraidGroup.σ (n := m + 1) i)).hom =
        endConjAlgEquiv ℂ (rightPowIso X (m + 1)) _
      rw [endConjAlgEquiv_apply, BraidRep.rep_σ, ePlace_braiding_comp_rightPowIso,
        Iso.inv_hom_id_assoc]
  intro g
  have := key ((endConjAlgEquiv ℂ (rightPowIso X m)).symm g)
  rwa [AlgEquiv.apply_symm_apply] at this

end VerlindeSL
