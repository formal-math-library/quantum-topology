import Canon.Lemmas.StatementNotions.WebsterWilliamson.CircleBundle

/-!
# Torus bundles

A free quotient by a torus is a tower of free quotients by circles. So the derived direct image of
a constant object along a torus bundle is built from shifts of the constant object on the base.

## Main results

* `IsFreeQuotient.exists_factor`: the tower.
* `prop_directImage_torusBundle`: every triangulated class of objects that
  contains the constant object on the base contains the direct image.
-/

universe w

open CategoryTheory Limits TopologicalSpace Topology Pretriangulated TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {P X B : TopCat.{0}}

/-- A free quotient by a torus is a free quotient by a circle followed by one by a smaller torus. -/
theorem IsFreeQuotient.exists_factor {n : ℕ} [T2Space P] [MulAction (Fin (n + 1) → Circle) P]
    [ContinuousSMul (Fin (n + 1) → Circle) P] {q : P ⟶ B}
    (hq : IsFreeQuotient (Fin (n + 1) → Circle) q) :
    ∃ (X : TopCat.{0}) (p : P ⟶ X) (r : X ⟶ B) (_ : T2Space X) (_ : MulAction Circle P)
      (_ : ContinuousSMul Circle P) (_ : MulAction (Fin n → Circle) X)
      (_ : ContinuousSMul (Fin n → Circle) X), p ≫ r = q ∧ IsFreeQuotient Circle p ∧
        IsFreeQuotient (Fin n → Circle) r := by
  let c (t : Circle) (s : Fin n → Circle) : Fin (n + 1) → Circle := Fin.cons t s
  have hc {t t' : Circle} {s s' : Fin n → Circle} : c t s * c t' s' = c (t * t') (s * s') := by
    funext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [c]
  have hc₁ : c 1 1 = 1 := by funext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [c]
  let a : MulAction Circle P :=
    { smul := fun t e ↦ c t 1 • e
      one_smul := fun e ↦ by change c 1 1 • e = e; rw [hc₁, one_smul]
      mul_smul := fun t t' e ↦ by
        change c (t * t') 1 • e = c t 1 • c t' 1 • e
        rw [smul_smul, hc, one_mul] }
  have hts (t : Circle) (s : Fin n → Circle) (e : P) : t • c 1 s • e = c t s • e := by
    change c t 1 • c 1 s • e = c t s • e
    rw [smul_smul, hc, mul_one, one_mul]
  have ha : ContinuousSMul Circle P := ⟨by
    change Continuous fun z : Circle × P ↦ c z.1 1 • z.2
    refine Continuous.smul (continuous_pi fun i ↦ ?_) continuous_snd
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact continuous_fst
    · exact continuous_const⟩
  let π : P → MulAction.orbitRel.Quotient Circle P := Quotient.mk _
  have hπ : IsOpenQuotientMap π := MulAction.isOpenQuotientMap_quotientMk
  have hπ' (e e' : P) : π e = π e' ↔ ∃ t : Circle, e' = t • e := by
    rw [eq_comm, show π e' = π e ↔ _ from Quotient.eq, MulAction.orbitRel_apply]
    exact exists_congr fun t ↦ eq_comm
  have hsmul {s : Fin n → Circle} {e e' : P} (h : π e = π e') : π (c 1 s • e) = π (c 1 s • e') := by
    obtain ⟨t, rfl⟩ := (hπ' _ _).1 h
    refine (hπ' _ _).2 ⟨t, ?_⟩
    change c 1 s • c t 1 • e = t • c 1 s • e
    rw [hts, smul_smul, hc, one_mul, mul_one]
  let b : MulAction (Fin n → Circle) (MulAction.orbitRel.Quotient Circle P) :=
    { smul := fun s ↦ Quotient.lift (fun e ↦ π (c 1 s • e)) fun _ _ h ↦ hsmul (Quotient.sound h)
      one_smul := by
        rintro ⟨e⟩
        exact congrArg π (by rw [hc₁, one_smul])
      mul_smul := by
        rintro s s' ⟨e⟩
        exact congrArg π (by rw [smul_smul, hc, one_mul]) }
  have hb : ContinuousSMul (Fin n → Circle) (MulAction.orbitRel.Quotient Circle P) := by
    refine ⟨(IsOpenQuotientMap.id.prodMap hπ).isQuotientMap.continuous_iff.2 ?_⟩
    change Continuous fun z : (Fin n → Circle) × P ↦ π (c 1 z.1 • z.2)
    refine hπ.continuous.comp (Continuous.smul (continuous_pi fun i ↦ ?_) continuous_snd)
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact continuous_const
    · exact (continuous_apply i).comp continuous_fst
  have hT : T2Space (MulAction.orbitRel.Quotient Circle P) := by
    refine (t2Space_iff_of_isOpenQuotientMap hπ).2 ?_
    have h := isClosedMap_snd_of_compactSpace (X := Circle) (Y := P × P)
      {z | z.2.2 = z.1 • z.2.1} (isClosed_eq (by fun_prop) (by fun_prop))
    convert h using 1
    ext z
    simp [hπ']
  have hqπ (e e' : P) (h : π e = π e') : q e = q e' := by
    obtain ⟨t, rfl⟩ := (hπ' _ _).1 h
    exact (hq.apply_eq_iff _ _).2 ⟨_, rfl⟩
  let r : TopCat.of (MulAction.orbitRel.Quotient Circle P) ⟶ B := TopCat.ofHom
    ⟨Quotient.lift q fun _ _ h ↦ hqπ _ _ (Quotient.sound h),
      hπ.isQuotientMap.continuous_iff.2 q.hom.continuous⟩
  refine ⟨TopCat.of (MulAction.orbitRel.Quotient Circle P), TopCat.ofHom ⟨π, hπ.continuous⟩, r, hT,
    a, ha, b, hb, rfl, ⟨hπ.surjective, ?_, ?_, hπ'⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact MulAction.isClosedMap_quotient (α := Circle)
  · intro t e h
    exact congrFun (hq.free _ _ h) 0
  · exact fun x ↦ let ⟨e, he⟩ := hq.surjective x; ⟨π e, he⟩
  · intro s hs
    rw [← Set.image_preimage_eq s hπ.surjective, ← Set.image_comp]
    exact hq.isClosedMap _ (hs.preimage hπ.continuous)
  · intro s x h
    obtain ⟨e, rfl⟩ := hπ.surjective x
    obtain ⟨t, ht⟩ := (hπ' _ _).1 h
    have h' := hq.free (c t s) e ((hts t s e).symm.trans ht.symm)
    exact funext fun i ↦ congrFun h' i.succ
  · intro x x'
    obtain ⟨e, rfl⟩ := hπ.surjective x
    obtain ⟨e', rfl⟩ := hπ.surjective x'
    refine (hq.apply_eq_iff e e').trans ⟨fun ⟨g, hg⟩ ↦ ⟨Fin.tail g, ?_⟩, fun ⟨s, hs⟩ ↦ ?_⟩
    · refine ((hπ' _ _).2 ⟨g 0, hg.trans ?_⟩).symm
      rw [hts]
      exact congrArg (· • e) (Fin.cons_self_tail g).symm
    · obtain ⟨t, ht⟩ := (hπ' _ _).1 hs
      refine ⟨c t⁻¹ s, ?_⟩
      rw [← hts, ht, inv_smul_smul]

variable {R : Type} [Ring R]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} R) X)]

attribute [local instance] directImagePlusCommShift

/-- The direct image of the constant object on a circle bundle `P` over `X` is built from that of
the constant object on `X`. -/
theorem prop_directImage_circleBundle (S : ObjectProperty (DPlus R B)) [S.IsTriangulated]
    [S.IsClosedUnderIsomorphisms] [T2Space P] [MulAction Circle P] [ContinuousSMul Circle P]
    {p : P ⟶ X} (hp : IsFreeQuotient Circle p) (r : X ⟶ B) (E : DPlus R (TopCat.of PUnit.{1}))
    [E.IsGE 0] [E.IsLE 0]
    (h : S ((directImagePlus R r).obj ((inverseImagePlus R (toPoint X)).obj E))) :
    S ((directImagePlus R (p ≫ r)).obj ((inverseImagePlus R (toPoint P)).obj E)) := by
  obtain ⟨a, b, hT⟩ := IsConeOf.map (directImagePlus R r) (isUnitCone_circleBundle hp E)
  have h₁ := S.ext_of_isTriangulatedClosed₂ _ hT h
    (S.prop_of_iso (((directImagePlus R r).commShiftIso (-1 : ℤ)).symm.app _) (S.le_shift (-1) _ h))
  exact S.prop_of_iso ((directImagePlus R r).mapIso ((directImagePlus R p).mapIso
    ((inverseImagePlusCompIso p (toPoint X)).app E)) ≪≫ (directImageCompIso R p r).symm.app _) h₁

/-- The direct image of the constant object on a torus bundle is built from the constant object on
the base. -/
theorem prop_directImage_torusBundle (S : ObjectProperty (DPlus R B)) [S.IsTriangulated]
    [S.IsClosedUnderIsomorphisms] {n : ℕ} [T2Space P] [MulAction (Fin n → Circle) P]
    [ContinuousSMul (Fin n → Circle) P] {q : P ⟶ B} (hq : IsFreeQuotient (Fin n → Circle) q)
    (E : DPlus R (TopCat.of PUnit.{1})) [E.IsGE 0] [E.IsLE 0]
    (h : S ((inverseImagePlus R (toPoint B)).obj E)) :
    S ((directImagePlus R q).obj ((inverseImagePlus R (toPoint P)).obj E)) := by
  induction n generalizing P with
  | zero =>
    have : IsIso q := by
      refine TopCat.isIso_of_bijective_of_isClosedMap q ⟨fun e e' h ↦ ?_, hq.surjective⟩
        hq.isClosedMap
      obtain ⟨g, rfl⟩ := (hq.apply_eq_iff e e').1 h
      rw [Subsingleton.elim g 1, one_smul]
    exact S.prop_of_iso (asIso ((directImageAdjunction R q).unit.app _) ≪≫
      (directImagePlus R q).mapIso ((inverseImagePlusCompIso q (toPoint B)).app E)) h
  | succ n ih =>
    obtain ⟨X, p, r, _, _, _, _, _, rfl, hp, hr⟩ := hq.exists_factor
    exact prop_directImage_circleBundle S hp r E (ih hr)

end StatementNotions.WebsterWilliamson
