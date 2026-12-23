/-
The endomorphisms of the tensor powers of the vector object of the Verlinde category, from the
endomorphisms of the comodules of words.
-/
import Canon.Lemmas.KazhdanWenzl.WordComoduleHecke
import Canon.Lemmas.VerlindeSL.Semisimple
import Canon.Lemmas.VerlindeSL.VectorObject

/-!
# Endomorphisms of the tensor powers of the vector object of the Verlinde category

Let `V` be the vector comodule of `O_q(SL_n)` over `ℂ` and `X` its class in the Verlinde category
`VerlindeSL.Ver q n`, the vector object `VerlindeSL.Ver.vectorObj q n`. The endomorphisms of the
tensor powers of `X` are the classes of the endomorphisms of the tensor powers of `V`, that is of
the comodules of words, modulo negligible ones.

* `VerlindeSL.Ver.powIso`: the class of `lpow V m` is `lpow X m`.
* `VerlindeSL.Ver.powEnd`: the algebra homomorphism `End (lpow V m) → End (lpow X m)`; it is
  onto (`VerlindeSL.Ver.powEnd_surjective`), its kernel consists of the negligible endomorphisms
  (`VerlindeSL.Ver.powEnd_eq_zero_iff`), and it is compatible with tensoring with the vector
  object (`VerlindeSL.Ver.powEnd_whiskerRight`) and with placing an endomorphism of `V ⊗ V` on
  two neighbouring factors (`VerlindeSL.Ver.powEnd_ePlace`).
* `VerlindeSL.Ver.wordEnd`: the same from the endomorphisms of the comodule of words; it is
  onto (`VerlindeSL.Ver.wordEnd_surjective`), its kernel consists of the negligible
  endomorphisms (`VerlindeSL.Ver.wordEnd_eq_zero_iff`), it is compatible with the tower of the
  Hecke algebras (`VerlindeSL.Ver.wordEnd_heckeEnd_incl`), and the generators of the Hecke
  algebra go to `t - (1 + t) e_i` for the class `e` of the antisymmetrizer
  (`VerlindeSL.Ver.wordEnd_heckeEnd_T`).
* `VerlindeSL.Ver.exists_swap`: isomorphisms `X ⊗ lpow X m ≅ lpow X m ⊗ X` that carry `X ◁ g`
  to `g ▷ X`, from the braiding of comodules with the vector comodule.

The lemmas are stated for `VerlindeSL.vectorClass q n`, the vector object as an object of the
quotient of the tilting comodules by the negligible morphisms, of which the Verlinde category
is the packed form.
-/

open CategoryTheory MonoidalCategory QuantumGroup KazhdanWenzl

namespace VerlindeSL

variable (q : ℂˣ) (n : ℕ)

/-- The tensor powers of the vector comodule are tilting. -/
theorem tilting_lpow : ∀ m : ℕ, tilting q n (lpow (OqSL.vectorComodule q n) m)
  | 0 => tilting_unit q n
  | m + 1 => tilting_tensor (tilting_lpow m) (tilting_vectorComodule q n)

/-- The vector comodule, as a tilting comodule. -/
noncomputable abbrev vectorTilting : (tilting q n).FullSubcategory :=
  ⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩

/-- The class of the vector comodule in the quotient of the tilting comodules by the negligible
morphisms. It is the vector object `Ver.vectorObj q n` of the Verlinde category, as an object
of the quotient category itself. -/
noncomputable abbrev vectorClass : (negligibleIdeal q n).Quotient :=
  (negligibleIdeal q n).quotientFunctor.obj (vectorTilting q n)

/-- The `m`-th tensor power of the vector comodule, as a tilting comodule. -/
noncomputable abbrev tiltingPow (m : ℕ) : (tilting q n).FullSubcategory :=
  ⟨lpow (OqSL.vectorComodule q n) m, tilting_lpow q n m⟩

/-- The class of the `m`-th tensor power of the vector comodule in the Verlinde category is the
`m`-th tensor power of the vector object. -/
noncomputable def Ver.powIso : ∀ m : ℕ,
    (negligibleIdeal q n).quotientFunctor.obj (tiltingPow q n m) ≅ lpow (vectorClass q n) m
  | 0 => Iso.refl _
  | m + 1 => whiskerRightIso (Ver.powIso m) (vectorClass q n)

/-- The passage from the endomorphisms of a tilting comodule to the endomorphisms of its class
in the Verlinde category, as an algebra homomorphism. -/
noncomputable def Ver.classEnd (Y : (tilting q n).FullSubcategory) :
    End Y.obj →ₐ[ℂ] End ((negligibleIdeal q n).quotientFunctor.obj Y) :=
  AlgHom.ofLinearMap
    (((negligibleIdeal q n).quotientFunctor.mapLinearMap ℂ (X := Y) (Y := Y)).comp
      (InducedCategory.homLinearEquiv (R := ℂ) (X := Y) (Y := Y)).symm.toLinearMap)
    ((negligibleIdeal q n).quotientFunctor.map_id Y)
    (fun f g => (negligibleIdeal q n).quotientFunctor.map_comp
      (ObjectProperty.homMk g) (ObjectProperty.homMk f))

/-- The algebra homomorphism from the endomorphisms of the `m`-th tensor power of the vector
comodule to the endomorphisms of the `m`-th tensor power of the vector object of the Verlinde
category: the passage to classes modulo negligible morphisms. -/
noncomputable def Ver.powEnd (m : ℕ) :
    End (lpow (OqSL.vectorComodule q n) m) →ₐ[ℂ] End (lpow (vectorClass q n) m) :=
  (endConjAlgEquiv ℂ (Ver.powIso q n m)).toAlgHom.comp (Ver.classEnd q n (tiltingPow q n m))

/-- The value of `Ver.powEnd`: the class of the endomorphism, carried over by `Ver.powIso`. -/
theorem Ver.powEnd_apply (m : ℕ) (f : End (lpow (OqSL.vectorComodule q n) m)) :
    Ver.powEnd q n m f = (Ver.powIso q n m).inv ≫
      (negligibleIdeal q n).quotientFunctor.map
        (ObjectProperty.homMk f : tiltingPow q n m ⟶ tiltingPow q n m) ≫
        (Ver.powIso q n m).hom :=
  endConjAlgEquiv_apply ℂ _ _

/-- Every endomorphism of a tensor power of the vector object is the class of an endomorphism of
the tensor power of the vector comodule. -/
theorem Ver.powEnd_surjective (m : ℕ) : Function.Surjective (Ver.powEnd q n m) := by
  intro φ
  obtain ⟨a, ha⟩ := Ver.quotientFunctor_map_surjective (tiltingPow q n m) (tiltingPow q n m)
    ((Ver.powIso q n m).hom ≫ φ ≫ (Ver.powIso q n m).inv)
  refine ⟨a.hom, ?_⟩
  rw [Ver.powEnd_apply]
  have : (ObjectProperty.homMk a.hom : tiltingPow q n m ⟶ tiltingPow q n m) = a := rfl
  rw [this, ha]
  simp

/-- An endomorphism of a tensor power of the vector comodule vanishes in the Verlinde category
exactly when it is negligible. -/
theorem Ver.powEnd_eq_zero_iff (m : ℕ) (f : End (lpow (OqSL.vectorComodule q n) m)) :
    Ver.powEnd q n m f = 0 ↔ ∀ g : End (lpow (OqSL.vectorComodule q n) m),
      quantumTraceB (lpow (OqSL.vectorComodule q n) m) (f ≫ g) = 0 := by
  rw [Ver.powEnd_apply]
  constructor
  · intro h g
    have h0 : (negligibleIdeal q n).quotientFunctor.map
        (ObjectProperty.homMk f : tiltingPow q n m ⟶ tiltingPow q n m) = 0 := by
      have := congrArg (fun x => (Ver.powIso q n m).hom ≫ x ≫ (Ver.powIso q n m).inv) h
      simpa using this
    exact (Ver.quotientFunctor_map_eq_zero_iff_forall _).1 h0 (ObjectProperty.homMk g)
  · intro h
    have h0 : (negligibleIdeal q n).quotientFunctor.map
        (ObjectProperty.homMk f : tiltingPow q n m ⟶ tiltingPow q n m) = 0 :=
      (Ver.quotientFunctor_map_eq_zero_iff_forall _).2 fun g => h g.hom
    rw [h0]
    simp

/-- Tensoring with the vector comodule on the right goes to tensoring with the vector object. -/
theorem Ver.powEnd_whiskerRight (m : ℕ) (f : End (lpow (OqSL.vectorComodule q n) m)) :
    Ver.powEnd q n (m + 1) (f ▷ OqSL.vectorComodule q n) =
      Ver.powEnd q n m f ▷ vectorClass q n := by
  rw [Ver.powEnd_apply, Ver.powEnd_apply]
  change (Ver.powIso q n m).inv ▷ vectorClass q n ≫
    (negligibleIdeal q n).quotientFunctor.map
      (ObjectProperty.homMk f : tiltingPow q n m ⟶ tiltingPow q n m) ▷ vectorClass q n ≫
    (Ver.powIso q n m).hom ▷ vectorClass q n = _
  rw [← comp_whiskerRight, ← comp_whiskerRight]

/-- The class in the Verlinde category of an endomorphism of the tensor square of the vector
comodule, an endomorphism of the tensor square of the vector object. -/
noncomputable def Ver.squareEnd (e : End (OqSL.vectorComodule q n ⊗ OqSL.vectorComodule q n)) :
    vectorClass q n ⊗ vectorClass q n ⟶ vectorClass q n ⊗ vectorClass q n :=
  (negligibleIdeal q n).quotientFunctor.map
    (ObjectProperty.homMk e : vectorTilting q n ⊗ vectorTilting q n ⟶
      vectorTilting q n ⊗ vectorTilting q n)

/-- An endomorphism of the tensor square of the vector comodule placed on the last two factors
of a tensor power goes to its class placed on the last two factors. -/
theorem Ver.powEnd_lastTwo (m : ℕ)
    (e : End (OqSL.vectorComodule q n ⊗ OqSL.vectorComodule q n)) :
    Ver.powEnd q n (m + 2) (lastTwo e (lpow (OqSL.vectorComodule q n) m)) =
      lastTwo (Ver.squareEnd q n e) (lpow (vectorClass q n) m) := by
  rw [Ver.powEnd_apply]
  have h1 : (negligibleIdeal q n).quotientFunctor.map
      (ObjectProperty.homMk (lastTwo e (lpow (OqSL.vectorComodule q n) m)) :
        tiltingPow q n (m + 2) ⟶ tiltingPow q n (m + 2)) =
      lastTwo (Ver.squareEnd q n e)
        ((negligibleIdeal q n).quotientFunctor.obj (tiltingPow q n m)) := rfl
  have h2 := lastTwo_comm (Ver.squareEnd q n e) (Ver.powIso q n m).hom
  change ((Ver.powIso q n m).inv ▷ vectorClass q n) ▷ vectorClass q n ≫ _ ≫
    ((Ver.powIso q n m).hom ▷ vectorClass q n) ▷ vectorClass q n = _
  rw [h1, ← h2, ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, id_whiskerRight, Category.id_comp]

/-- An endomorphism of the tensor square of the vector comodule placed on two neighbouring
factors of a tensor power goes to its class placed on the same factors. -/
theorem Ver.powEnd_ePlace (e : End (OqSL.vectorComodule q n ⊗ OqSL.vectorComodule q n)) :
    ∀ (m i : ℕ), Ver.powEnd q n m (ePlace e m i) = ePlace (Ver.squareEnd q n e) m i
  | 0, _ => map_zero _
  | 1, _ => map_zero _
  | m + 2, i => by
    by_cases hi : i = m
    · rw [hi, ePlace_last, ePlace_last]
      exact Ver.powEnd_lastTwo q n m e
    · have h1 : ePlace e (m + 2) i = ePlace e (m + 1) i ▷ OqSL.vectorComodule q n := by
        simp [ePlace, hi]
      have h2 : ePlace (Ver.squareEnd q n e) (m + 2) i =
          ePlace (Ver.squareEnd q n e) (m + 1) i ▷ vectorClass q n := by
        simp [ePlace, hi]
      rw [h1, h2, ← Ver.powEnd_ePlace e (m + 1) i]
      exact Ver.powEnd_whiskerRight q n (m + 1) _

/-- The algebra homomorphism from the endomorphisms of the comodule of words of length `m` to
the endomorphisms of the `m`-th tensor power of the vector object of the Verlinde category. -/
noncomputable def Ver.wordEnd (m : ℕ) :
    End (OqSL.wordComodule q n m) →ₐ[ℂ] End (lpow (vectorClass q n) m) :=
  (Ver.powEnd q n m).comp (endConjAlgEquiv ℂ (OqSL.wordLpowIso q n m)).toAlgHom

/-- The value of `Ver.wordEnd`: carry the endomorphism to the tensor power of the vector
comodule and pass to its class. -/
theorem Ver.wordEnd_apply (m : ℕ) (f : End (OqSL.wordComodule q n m)) :
    Ver.wordEnd q n m f = Ver.powEnd q n m
      ((OqSL.wordLpowIso q n m).inv ≫ f ≫ (OqSL.wordLpowIso q n m).hom) :=
  congrArg (Ver.powEnd q n m) (endConjAlgEquiv_apply ℂ _ _)

/-- On the action of the Hecke algebra on words, `Ver.wordEnd` is the class of its action on the
tensor power of the vector comodule. -/
theorem Ver.wordEnd_heckeEnd (m : ℕ)
    (x : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) :
    Ver.wordEnd q n m (OqSL.heckeEnd q n m x) = Ver.powEnd q n m (OqSL.lpowHecke q n m x) :=
  rfl

/-- Every endomorphism of a tensor power of the vector object comes from an endomorphism of the
comodule of words. -/
theorem Ver.wordEnd_surjective (m : ℕ) : Function.Surjective (Ver.wordEnd q n m) :=
  (Ver.powEnd_surjective q n m).comp (endConjAlgEquiv ℂ (OqSL.wordLpowIso q n m)).surjective

/-- The quantum trace is invariant under conjugation by an isomorphism. -/
theorem quantumTrace_conj {X Y : FDComod ℂ (OqSL ℂ q n).1} (Λ : X ≅ Y) (a : X ⟶ X) :
    quantumTraceB Y (Λ.inv ≫ a ≫ Λ.hom) = quantumTraceB X a := by
  rw [quantumTrace_comp_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- An endomorphism of the comodule of words vanishes on the tensor power of the vector object
exactly when it is negligible: its composites with all endomorphisms have quantum trace `0`. -/
theorem Ver.wordEnd_eq_zero_iff (m : ℕ) (f : End (OqSL.wordComodule q n m)) :
    Ver.wordEnd q n m f = 0 ↔ ∀ g : End (OqSL.wordComodule q n m),
      quantumTraceB (OqSL.wordComodule q n m) (f ≫ g) = 0 := by
  rw [Ver.wordEnd_apply, Ver.powEnd_eq_zero_iff]
  constructor
  · intro h g
    have h1 := h ((OqSL.wordLpowIso q n m).inv ≫ g ≫ (OqSL.wordLpowIso q n m).hom)
    have e : ((OqSL.wordLpowIso q n m).inv ≫ f ≫ (OqSL.wordLpowIso q n m).hom) ≫
        (OqSL.wordLpowIso q n m).inv ≫ g ≫ (OqSL.wordLpowIso q n m).hom =
        (OqSL.wordLpowIso q n m).inv ≫ (f ≫ g) ≫ (OqSL.wordLpowIso q n m).hom := by
      simp
    rw [e, quantumTrace_conj] at h1
    exact h1
  · intro h g
    have h1 := h ((OqSL.wordLpowIso q n m).hom ≫ g ≫ (OqSL.wordLpowIso q n m).inv)
    have e : ((OqSL.wordLpowIso q n m).inv ≫ f ≫ (OqSL.wordLpowIso q n m).hom) ≫ g =
        (OqSL.wordLpowIso q n m).inv ≫
          (f ≫ (OqSL.wordLpowIso q n m).hom ≫ g ≫ (OqSL.wordLpowIso q n m).inv) ≫
          (OqSL.wordLpowIso q n m).hom := by
      simp
    rw [e, quantumTrace_conj]
    exact h1

/-- For `n ≥ 1` the braiding with the vector comodule gives, in the Verlinde category, an
isomorphism between the two tensor products of the vector object with the class of a tensor
power of the vector comodule, natural in the endomorphisms of the latter. -/
theorem Ver.exists_classSwap (hn : 0 < n) (m : ℕ) :
    ∃ β : vectorClass q n ⊗ (negligibleIdeal q n).quotientFunctor.obj (tiltingPow q n m) ≅
        (negligibleIdeal q n).quotientFunctor.obj (tiltingPow q n m) ⊗ vectorClass q n,
      ∀ a : tiltingPow q n m ⟶ tiltingPow q n m,
        (vectorClass q n ◁ (negligibleIdeal q n).quotientFunctor.map a) ≫ β.hom =
          β.hom ≫ ((negligibleIdeal q n).quotientFunctor.map a ▷ vectorClass q n) := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((q : ℂ)⁻¹) hn
  have hc' : c ^ n * (q : ℂ) = 1 := by rw [hc, inv_mul_cancel₀ q.ne_zero]
  let bT : tiltingPow q n m ⊗ vectorTilting q n ≅ vectorTilting q n ⊗ tiltingPow q n m :=
    (tilting q n).isoMk (braidIso hc' (lpow (OqSL.vectorComodule q n) m))
  refine ⟨(negligibleIdeal q n).quotientFunctor.mapIso bT.symm, fun a => ?_⟩
  have hT : (vectorTilting q n ◁ a) ≫ bT.inv = bT.inv ≫ (a ▷ vectorTilting q n) := by
    ext
    change (OqSL.vectorComodule q n ◁ a.hom) ≫
        (braidIso hc' (lpow (OqSL.vectorComodule q n) m)).inv =
      (braidIso hc' (lpow (OqSL.vectorComodule q n) m)).inv ≫
        (a.hom ▷ OqSL.vectorComodule q n)
    rw [Iso.comp_inv_eq, Category.assoc, braidIso_naturality hc' a.hom, Iso.inv_hom_id_assoc]
  exact ((negligibleIdeal q n).quotientFunctor.map_comp _ _).symm.trans
    ((congrArg (negligibleIdeal q n).quotientFunctor.map hT).trans
      ((negligibleIdeal q n).quotientFunctor.map_comp _ _))

/-- For `n = 0` the vector object of the Verlinde category is a zero object. -/
theorem Ver.id_vectorClass_eq_zero (hn : n = 0) : 𝟙 (vectorClass q n) = 0 := by
  have : IsEmpty (Fin n) := by
    rw [hn]
    infer_instance
  have h : 𝟙 (vectorTilting q n) = 0 := by
    ext
    apply FDComod.hom_ext
    exact LinearMap.ext fun x => Subsingleton.elim (α := Fin n → ℂ) _ _
  exact ((negligibleIdeal q n).quotientFunctor.map_id _).symm.trans
    ((congrArg (negligibleIdeal q n).quotientFunctor.map h).trans
      ((negligibleIdeal q n).quotientFunctor.map_zero _ _))

/-- The two tensor products of the vector object of the Verlinde category with one of its
tensor powers are isomorphic, naturally in the endomorphisms of the tensor power: for `n ≥ 1`
through the braiding of comodules with the vector comodule, while for `n = 0` both are zero
objects. -/
theorem Ver.exists_swap (m : ℕ) :
    ∃ s : vectorClass q n ⊗ lpow (vectorClass q n) m ≅
        lpow (vectorClass q n) m ⊗ vectorClass q n,
      ∀ g : lpow (vectorClass q n) m ⟶ lpow (vectorClass q n) m,
        (vectorClass q n ◁ g) ≫ s.hom = s.hom ≫ (g ▷ vectorClass q n) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have h0 := Ver.id_vectorClass_eq_zero q n hn
    have h1 : Limits.IsZero (vectorClass q n ⊗ lpow (vectorClass q n) m) := by
      rw [Limits.IsZero.iff_id_eq_zero, ← id_whiskerRight, h0,
        MonoidalPreadditive.zero_whiskerRight]
    have h2 : Limits.IsZero (lpow (vectorClass q n) m ⊗ vectorClass q n) := by
      rw [Limits.IsZero.iff_id_eq_zero, ← whiskerLeft_id, h0,
        MonoidalPreadditive.whiskerLeft_zero]
    exact ⟨h1.iso h2, fun g => h1.eq_of_src _ _⟩
  · obtain ⟨β, hβ⟩ := Ver.exists_classSwap q n hn m
    refine ⟨whiskerLeftIso (vectorClass q n) (Ver.powIso q n m).symm ≪≫ β ≪≫
      whiskerRightIso (Ver.powIso q n m) (vectorClass q n), fun g => ?_⟩
    obtain ⟨a, ha⟩ := Ver.quotientFunctor_map_surjective (tiltingPow q n m) (tiltingPow q n m)
      ((Ver.powIso q n m).hom ≫ g ≫ (Ver.powIso q n m).inv)
    have e1 : g ≫ (Ver.powIso q n m).inv =
        (Ver.powIso q n m).inv ≫ (negligibleIdeal q n).quotientFunctor.map a := by
      rw [ha]
      simp
    have e2 : (Ver.powIso q n m).hom ≫ g =
        (negligibleIdeal q n).quotientFunctor.map a ≫ (Ver.powIso q n m).hom := by
      rw [ha]
      simp
    have e1' : vectorClass q n ◁ g ≫ vectorClass q n ◁ (Ver.powIso q n m).inv =
        vectorClass q n ◁ (Ver.powIso q n m).inv ≫
          vectorClass q n ◁ (negligibleIdeal q n).quotientFunctor.map a := by
      rw [← MonoidalCategory.whiskerLeft_comp, e1, MonoidalCategory.whiskerLeft_comp]
    have e2' : (Ver.powIso q n m).hom ▷ vectorClass q n ≫ g ▷ vectorClass q n =
        (negligibleIdeal q n).quotientFunctor.map a ▷ vectorClass q n ≫
          (Ver.powIso q n m).hom ▷ vectorClass q n := by
      rw [← comp_whiskerRight, e2, comp_whiskerRight]
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
      Category.assoc]
    rw [reassoc_of% e1', reassoc_of% (hβ a), e2']

/-- The tower of Hecke algebras acts compatibly with the tower of the tensor powers of the
vector object. -/
theorem Ver.wordEnd_heckeEnd_incl (m : ℕ)
    (x : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) :
    Ver.wordEnd q n (m + 1) (OqSL.heckeEnd q n (m + 1)
        (HeckeAlgebraB.incl ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (Nat.le_succ m) x)) =
      Ver.wordEnd q n m (OqSL.heckeEnd q n m x) ▷ vectorClass q n := by
  rw [Ver.wordEnd_heckeEnd, Ver.wordEnd_heckeEnd, OqSL.lpowHecke_incl]
  exact Ver.powEnd_whiskerRight q n m _

/-- The generators of the Hecke algebra act on the tensor powers of the vector object by
`t - (1 + t) e`, with the class `e` of the antisymmetrizer placed on two neighbouring factors. -/
theorem Ver.wordEnd_heckeEnd_T (ht : 1 + (q : ℂ) ^ 2 ≠ 0) (m : ℕ) (i : Fin (m - 1)) :
    Ver.wordEnd q n m (OqSL.heckeEnd q n m
        (HeckeAlgebraB.T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i)) =
      (q : ℂ) ^ 2 • 𝟙 (lpow (vectorClass q n) m) -
        (1 + (q : ℂ) ^ 2) • ePlace (Ver.squareEnd q n (OqSL.vectorAntisym q n)) m i := by
  rw [Ver.wordEnd_heckeEnd, OqSL.lpowHecke_T_eq q n ht, ← Ver.powEnd_ePlace]
  exact (map_sub (Ver.powEnd q n m) _ _).trans (congrArg₂ (· - ·)
    ((map_smul (Ver.powEnd q n m) _ _).trans
      (congrArg _ (map_one (Ver.powEnd q n m))))
    (map_smul (Ver.powEnd q n m) _ _))

end VerlindeSL
