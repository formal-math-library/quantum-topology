import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.GaugeFactor

/-!
# An interchange of two actions gives mixed crossings

If the differences of the dots of two commuting actions are invertible, the interchange, multiplied
on one side by the factor `Q i j` of the dots, or minus the squared inverse difference for one
colour, and plain on the other side, is a mixing of the two actions.

## Main definitions

* `Canon.TwoKacMoody.Action.Interchange.crossings`: the mixed crossings.

## Main statements

* `Canon.TwoKacMoody.Action.Interchange.isMixing_crossings`: their laws.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.TwoKacMoody.Action

open SignedIndex MixedCrossings

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u} {A B : Action k D I} {Q : I → I → MvPolynomial (Fin 2) k}

namespace Interchange

variable (K : Interchange A B) (hiso : ∀ i M, IsIso (dotSub A B i M))
  (hiso' : ∀ i M, IsIso (dotSub B A i M))

include K hiso in
/-- The differences of the outer dots are invertible. -/
lemma isIso_dotSubOuter (i j : I) (M : D) :
    IsIso (dotSubOuter A A B i j M) ∧ IsIso (dotSubOuter A B B i j M) := by
  constructor
  · exact ⟨⟨K.outerStay hiso i j M, K.dotSubOuter_outerStay hiso i j M,
      K.outerStay_dotSubOuter hiso i j M⟩⟩
  · have h : dotSubOuter A B B i j M = K.past i j ((B.G (pos i)).obj M) ≫
        (B.G (pos j)).map (dotSub A B i M) ≫ K.back i j ((B.G (pos i)).obj M) := by
      have hn : (B.G (pos j)).map ((A.G (pos i)).map ((B.dot i).app M)) ≫
          K.back i j ((B.G (pos i)).obj M) = K.back i j ((B.G (pos i)).obj M) ≫
            (A.G (pos i)).map ((B.G (pos j)).map ((B.dot i).app M)) :=
        (K.iso (pos i) (pos j)).inv.naturality ((B.dot i).app M)
      simp only [dotSub, Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, hn,
        K.dot_back, Iso.hom_inv_id_app_assoc]
    have := hiso i M
    rw [h]
    infer_instance

/-- The crossing of `A` past two interchanged strands. -/
lemma past_cross_back (i j l : I) (M : D) :
    K.past i j ((A.G (pos l)).obj M) ≫ (B.G (pos j)).map (A.crossApp i l M) ≫
        K.back l j ((A.G (pos i)).obj M) =
      (A.G (pos i)).map (K.back l j M) ≫ A.crossApp i l ((B.G (pos j)).obj M) ≫
        (A.G (pos l)).map (K.past i j M) := by
  have h := (A.G (pos i)).map (K.back l j M) ≫= K.cross_left i l (pos j) M
  rw [← Functor.map_comp_assoc] at h
  simp only [Iso.inv_hom_id_app, Functor.comp_obj, CategoryTheory.Functor.map_id,
    Category.id_comp] at h
  rw [← reassoc_of% h]
  simp

/-- A crossing of `A` below two strands that are pushed back. -/
lemma cross_back_back (i j l : I) (M : D) :
    (B.G (pos i)).map (A.crossApp j l M) ≫ K.back l i ((A.G (pos j)).obj M) ≫
        (A.G (pos l)).map (K.back j i M) =
      K.back j i ((A.G (pos l)).obj M) ≫ (A.G (pos j)).map (K.back l i M) ≫
        A.crossApp j l ((B.G (pos i)).obj M) := by
  simpa [pastRight] using inv_comp_of_comp_hom (K.pastRight (pos j) (pos l) (pos i) M)
    (K.pastRight (pos l) (pos j) (pos i) M) (a := A.crossApp j l ((B.G (pos i)).obj M))
    (b := (B.G (pos i)).map (A.crossApp j l M)) (by simpa [pastRight] using K.cross_left j l _ M)

variable (Q) in
include K in
/-- The divided difference of the dots of `A B A`, moved to `A A B`. -/
lemma evalDiff₃_eq_conj (i j : I) (M : D) :
    evalDiff₃ A B A (Q i j) i j M = (A.G (pos i)).map (K.back i j M) ≫
      (KLR.dividedDiff (Q i j)
        (End.of ((A.dot i).app ((A.G (pos i)).obj ((B.G (pos j)).obj M))))
        (End.of ((A.G (pos i)).map ((A.G (pos i)).map ((B.dot j).app M))))
        (End.of ((A.G (pos i)).map ((A.dot i).app ((B.G (pos j)).obj M)))) : End _) ≫
      (A.G (pos i)).map (K.past i j M) := by
  rw [evalDiff₃_eq, ← reassoc_of% dividedDiff_intertwine (Q i j)
    (P := (A.G (pos i)).map (K.back i j M)) (K.dot_map_back i i j M)
    (K.map_dot_map_back i i j M)
    (c := End.of ((A.G (pos i)).map ((B.G (pos j)).map ((A.dot i).app M))))
    (c' := End.of ((A.G (pos i)).map ((A.dot i).app ((B.G (pos j)).obj M)))) (by
      show (A.G (pos i)).map _ ≫ _ = _ ≫ (A.G (pos i)).map _
      rw [← Functor.map_comp, K.dot_back, Functor.map_comp]),
    ← Functor.map_comp]
  simp

/-- The right side of the law for three strands of one colour, moved to `A A B`. -/
lemma stay_braid_eq (i : I) (M : D) :
    (A.G (pos i)).map (stayApp hiso' i M) ≫ stayApp hiso i ((A.G (pos i)).obj M) ≫
        (A.G (pos i)).map (stayApp hiso' i M) -
      stayApp hiso i ((A.G (pos i)).obj M) ≫ (A.G (pos i)).map (stayApp hiso' i M) ≫
        stayApp hiso i ((A.G (pos i)).obj M) =
    (A.G (pos i)).map (K.back i i M) ≫
      (K.outerStay hiso i i M ≫ (A.G (pos i)).map (stayApp hiso i M) ≫
          (A.G (pos i)).map (stayApp hiso i M) +
        K.outerStay hiso i i M ≫ K.outerStay hiso i i M ≫
          (A.G (pos i)).map (stayApp hiso i M)) ≫
      (A.G (pos i)).map (K.past i i M) := by
  set u := (A.G (pos i)).map (stayApp hiso' i M)
  set v := stayApp hiso i ((A.G (pos i)).obj M)
  set c := (A.G (pos i)).map (K.back i i M)
  set c' := (A.G (pos i)).map (K.past i i M)
  set p := (A.G (pos i)).map (stayApp hiso i M)
  set q := K.outerStay hiso i i M
  have hcc : c ≫ c' = 𝟙 _ := by
    rw [← Functor.map_comp, back, past, Iso.inv_hom_id_app]
    exact (A.G (pos i)).map_id _
  have hu : u ≫ c = -(c ≫ p) := by
    refine (cancel_mono c').1 ?_
    rw [Category.assoc, hcc, Category.comp_id, Preadditive.neg_comp, Category.assoc,
      ← Functor.map_comp, K.stayInv_past hiso hiso', Functor.map_neg, Functor.map_comp,
      Preadditive.comp_neg, neg_neg, reassoc_of% hcc]
  have hv : v ≫ c = c ≫ q := by
    show v ≫ c = c ≫ c' ≫ v ≫ c
    rw [reassoc_of% hcc]
  have hqp : q ≫ p = p ≫ q := K.outerStay_comm hiso i M
  refine (cancel_mono c).1 ?_
  have hcc' : c' ≫ c = 𝟙 _ := by
    rw [← Functor.map_comp, back, past, Iso.hom_inv_id_app]
    exact (A.G (pos i)).map_id _
  simp only [Preadditive.sub_comp, Category.assoc, hcc', Category.comp_id, hu, hv,
    Preadditive.comp_neg, Preadditive.neg_comp, reassoc_of% hu, reassoc_of% hv,
    Preadditive.comp_add, hqp, reassoc_of% hqp]
  abel

section halves

variable {hiso} {hiso'} (hA : A.IsQuiverHecke Q) {X : MixedCrossings A B}
  (hr : ∀ i M, X.r i M = stayApp hiso i M) (hr' : ∀ i M, X.r' i M = stayApp hiso' i M)

include K hA hr hr'

/-- The half of the laws that begins with `A`, when the factor is on the swap that begins with
`A`. -/
theorem isHalfMixing_gauge_left
    (hf : ∀ i j M, X.f i j M = gaugeApp Q hiso i j M ≫ K.past i j M)
    (hg : ∀ i j M, X.g i j M = K.back j i M) : IsHalfMixing Q X where
  square_of_ne i j h M := by
    rw [hf, hg, gauge_app_of_ne hiso h, Category.assoc, Iso.hom_inv_id_app]
    exact Category.comp_id _
  square_self i M := by
    rw [hf, hg, hr, gauge_app_self, Category.assoc, Iso.hom_inv_id_app]
    exact Category.comp_id _
  dot_left i j M := by
    rw [hf, ← Category.assoc, dot_gauge, Category.assoc, Category.assoc, past, K.dot_left]
  dot_right i j M := by
    rw [hf, ← Category.assoc, map_dot_gauge, Category.assoc, Category.assoc, past, K.dot_right]
  stay_dotSub i M := by rw [hr]; exact stayInv_dotSub hiso i M
  dotSub_stay i M := by rw [hr]; exact dotSub_stayInv hiso i M
  isIso_dotSubOuter₁ i j M := (K.isIso_dotSubOuter hiso i j M).1
  isIso_dotSubOuter₂ i j M := (K.isIso_dotSubOuter hiso i j M).2
  hex_f i j l M := by
    simp only [hf, Functor.map_comp, Category.assoc]
    rw [reassoc_of% K.map_past_gauge (Q := Q) hiso j i l M,
      reassoc_of% K.map_past_gauge (Q := Q) hiso i j l M,
      ← K.cross_left i j (pos l) M, ← reassoc_of% K.gaugeOuter_comm (Q := Q) hiso i j l M,
      reassoc_of% K.gauge_cross (Q := Q) hiso i j l M hA,
      ← reassoc_of% K.gaugeOuter_comm (Q := Q) hiso j i l M]
  hex_g i j l M := by
    simp only [hg]
    exact (K.cross_back_back i j l M).symm
  middle_of_ne i j l h M := by
    simp only [hf, hg, Functor.map_comp, Category.assoc]
    rw [K.past_cross_back, K.gauge_map_back_assoc (Q := Q) hiso i l j M,
      reassoc_of% K.gaugeOuter_cross (Q := Q) hiso i l j M hA h]
  middle_difference i j h M := by
    simp only [hf, hg, Functor.map_comp, Category.assoc]
    rw [K.past_cross_back, K.gauge_map_back_assoc (Q := Q) hiso i i j M,
      K.evalDiff₃_eq_conj Q i j M, ← (K.gaugeOuter_cross_of_ne hiso i j M hA h).1]
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]
  middle_self i M := by
    simp only [hf, hg, hr, hr', Functor.map_comp, Category.assoc]
    rw [K.past_cross_back, K.gauge_map_back_assoc (Q := Q) hiso i i i M,
      K.stay_braid_eq hiso hiso', ← (K.gaugeOuter_cross_self hiso i M hA).1]
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]

/-- The half of the laws that begins with `A`, when the factor is on the swap that begins with
`B`. -/
theorem isHalfMixing_gauge_right (hf : ∀ i j M, X.f i j M = K.past i j M)
    (hg : ∀ i j M, X.g i j M = K.back j i M ≫ gaugeApp Q hiso j i M) : IsHalfMixing Q X where
  square_of_ne i j h M := by
    rw [hf, hg, gauge_app_of_ne hiso h]
    exact Iso.hom_inv_id_app_assoc (K.iso (pos i) (pos j)) M _
  square_self i M := by
    rw [hf, hg, hr, gauge_app_self]
    exact Iso.hom_inv_id_app_assoc (K.iso (pos i) (pos i)) M _
  dot_left i j M := by rw [hf, past, K.dot_left]
  dot_right i j M := by rw [hf, past, K.dot_right]
  stay_dotSub i M := by rw [hr]; exact stayInv_dotSub hiso i M
  dotSub_stay i M := by rw [hr]; exact dotSub_stayInv hiso i M
  isIso_dotSubOuter₁ i j M := (K.isIso_dotSubOuter hiso i j M).1
  isIso_dotSubOuter₂ i j M := (K.isIso_dotSubOuter hiso i j M).2
  hex_f i j l M := by
    simp only [hf]
    exact K.cross_left i j (pos l) M
  hex_g i j l M := by
    simp only [hg, Functor.map_comp, Category.assoc]
    rw [K.gauge_map_back_assoc (Q := Q) hiso j l i M,
      K.gauge_map_back_assoc (Q := Q) hiso l j i M,
      K.gauge_cross (Q := Q) hiso j l i M hA, reassoc_of% K.cross_back_back i j l M]
  middle_of_ne i j l h M := by
    simp only [hf, hg, Functor.map_comp, Category.assoc]
    rw [reassoc_of% K.past_cross_back i j l M, K.map_past_gauge (Q := Q) hiso l i j M,
      ← reassoc_of% K.map_gauge_cross (Q := Q) hiso i l j M hA h]
  middle_difference i j h M := by
    simp only [hf, hg, Functor.map_comp, Category.assoc]
    rw [reassoc_of% K.past_cross_back i j i M, K.map_past_gauge (Q := Q) hiso i i j M,
      K.evalDiff₃_eq_conj Q i j M, ← (K.gaugeOuter_cross_of_ne hiso i j M hA h).2]
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]
  middle_self i M := by
    simp only [hf, hg, hr, hr', Functor.map_comp, Category.assoc]
    rw [reassoc_of% K.past_cross_back i i i M, K.map_past_gauge (Q := Q) hiso i i i M,
      K.stay_braid_eq hiso hiso', ← (K.gaugeOuter_cross_self hiso i M hA).2]
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]

end halves

/-- The factor passes through the interchange as that of the other order. -/
lemma gauge_past (hQ : ∀ i j, rename (Equiv.swap 0 1) (Q i j) = Q j i) (i j : I) (M : D) :
    gaugeApp Q hiso i j M ≫ K.past i j M = K.past i j M ≫ gaugeApp Q hiso' j i M := by
  by_cases h : i = j
  · subst h
    rw [gauge_app_self, gauge_app_self, Preadditive.neg_comp, Preadditive.comp_neg,
      Category.assoc, K.stayInv_past hiso hiso', Preadditive.comp_neg,
      reassoc_of% K.stayInv_past hiso hiso', Preadditive.neg_comp, neg_neg, Category.assoc]
  · rw [gauge_app_of_ne hiso h, gauge_app_of_ne hiso' (Ne.symm h), evalPair₂_eq, evalPair₂_eq,
      evalPair_intertwine (Q i j) (P := K.past i j M) (K.dot_left i (pos j) M)
        (K.dot_right (pos i) j M)]
    refine congrArg (K.past i j M ≫ ·) ?_
    rw [← hQ i j]
    exact (KLR.evalPair_rename_swap (Q i j)
      (a := End.of ((B.dot j).app ((A.G (pos i)).obj M)))
      (b := End.of ((B.G (pos j)).map ((A.dot i).app M)))
      ((B.dot j).naturality ((A.dot i).app M))).symm

variable (Q) in
/-- The mixed crossings of two actions that commute, with the factor on the swap that begins with
the first. -/
def crossings : MixedCrossings A B where
  swap₁₂ i j := gauge Q hiso i j ≫ (K.iso (pos i) (pos j)).hom
  swap₂₁ i j := (K.iso (pos j) (pos i)).inv
  stay₁₂ i := stayInv hiso i
  stay₂₁ i := stayInv (K.isIso_dotSub_symm hiso) i

/-- The mixed crossings of two commuting actions with the quiver Hecke relations are a mixing. -/
theorem isMixing_crossings (hA : A.IsQuiverHecke Q) (hB : B.IsQuiverHecke Q)
    (hQ : ∀ i j, rename (Equiv.swap 0 1) (Q i j) = Q j i) :
    IsMixing Q (K.crossings Q hiso) where
  left := K.isHalfMixing_gauge_left hA (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    fun _ _ _ => rfl
  right := K.symm.isHalfMixing_gauge_right (hiso := K.isIso_dotSub_symm hiso) (hiso' := hiso) hB
    (X := (K.crossings Q hiso).symm) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    fun i j M => K.gauge_past hiso (K.isIso_dotSub_symm hiso) hQ i j M

end Interchange

end Canon.TwoKacMoody.Action

end
