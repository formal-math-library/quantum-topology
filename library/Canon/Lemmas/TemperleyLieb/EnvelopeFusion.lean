import Canon.Lemmas.TemperleyLieb.EnvelopeNegligible
import Canon.Lemmas.TemperleyLieb.FusionFunctor
import Canon.Lemmas.TemperleyLieb.NegligibleGenerated
import Canon.TensorCat.QuotientMonoidal

/-!
# Semisimplicity and fusion rules of the additive envelope modulo negligible morphisms

Let `I` be a tensor ideal of the additive envelope of the idempotent completion of the
Temperley–Lieb category whose members are the matrices with negligible entries. The quotient of
the idempotent completion by its negligible morphisms embeds fully and faithfully in the quotient
of the envelope by `I`, and every object of the latter is a finite direct sum of objects in the
image. The Schur family, the zero object and the fusion rules of the former therefore pass to
the latter.

* `envelopeFunctor`: the functor from the idempotent completion to the quotient of the envelope;
* `envelopeComparison`: the fully faithful linear functor from the quotient of the idempotent
  completion;
* `id_tensorUnit_envelopeQuotient_ne_zero`: the unit object of the quotient is not zero;
* `envelopeQuotient_schur`: the images of the Jones–Wenzl idempotents form a Hom-orthogonal
  family of nonzero objects with scalar endomorphisms, and every object is a finite direct sum
  of members of the family;
* `isZero_envelopeFunctor_obj_jwKaroubi`: the image of the first Jones–Wenzl idempotent of
  vanishing trace is a zero object;
* `envelopeFunctorTensorIso`: the functor `envelopeFunctor` respects tensor products of objects;
* `envelopeQuotient_fusion`: the fusion rules.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe u

namespace TemperleyLiebB

variable {k : Type u} [Field k] {δ : k}
  (I : CategoryTheory.TensorIdeal k (Mat_ (Idempotents.Karoubi (TLCat k δ))))

/-- The functor from the idempotent completion of the Temperley–Lieb category to the quotient of
its additive envelope by a tensor ideal: an object goes to the class of its one-member family. -/
noncomputable def envelopeFunctor : Idempotents.Karoubi (TLCat k δ) ⥤ I.Quotient :=
  Mat_.embedding _ ⋙ I.quotientFunctor

/-- The functor `envelopeFunctor I` is additive. -/
instance envelopeFunctor_additive : (envelopeFunctor I).Additive := by
  unfold envelopeFunctor
  infer_instance

/-- The functor `envelopeFunctor I` sends a scalar multiple of a morphism to the same multiple of
its image. -/
theorem envelopeFunctor_map_smul {P P' : Idempotents.Karoubi (TLCat k δ)} (c : k) (f : P ⟶ P') :
    (envelopeFunctor I).map (c • f) = c • (envelopeFunctor I).map f := by
  have h : (Mat_.embedding _).map (c • f) = c • (Mat_.embedding _).map f := by
    refine funext fun a => funext fun b => ?_
    rfl
  change I.quotientFunctor.map ((Mat_.embedding _).map (c • f)) = _
  rw [h, I.quotientFunctor.map_smul]
  rfl

/-- The functor `envelopeFunctor I` is full. -/
instance envelopeFunctor_full : (envelopeFunctor I).Full where
  map_surjective {P P'} g := by
    obtain ⟨F, rfl⟩ := I.quotientFunctor_map_surjective _ _ g
    exact ⟨F PUnit.unit PUnit.unit, rfl⟩

variable (hI : ∀ {M N : Mat_ (Idempotents.Karoubi (TLCat k δ))} (F : M ⟶ N),
  F ∈ I.hom M N ↔ ∀ i j, IsNegligible k δ (F i j).f)

include hI in
/-- If the members of the tensor ideal are the matrices with negligible entries, two morphisms
of the idempotent completion have the same image in the quotient exactly when their difference
is negligible. -/
theorem envelopeFunctor_map_eq_iff {P P' : Idempotents.Karoubi (TLCat k δ)} (f g : P ⟶ P') :
    (envelopeFunctor I).map f = (envelopeFunctor I).map g ↔ karoubiNegligibleRel k δ f g := by
  change I.quotientFunctor.map ((Mat_.embedding _).map f) =
    I.quotientFunctor.map ((Mat_.embedding _).map g) ↔ _
  rw [I.quotientFunctor_map_eq_iff, ← Functor.map_sub, hI]
  have e : (f - g).f = f.f - g.f := map_sub (Idempotents.Karoubi.inclusionHom P P') f g
  constructor
  · intro h
    have h' : IsNegligible k δ (f - g).f := h PUnit.unit PUnit.unit
    rwa [e] at h'
  · intro h _ _
    change IsNegligible k δ (f - g).f
    rw [e]
    exact h

/-- The functor from the quotient of the idempotent completion by the negligible morphisms to
the quotient of the additive envelope by a tensor ideal whose members are the matrices with
negligible entries. -/
noncomputable def envelopeComparison :
    Quotient (karoubiNegligibleRel k δ) ⥤ I.Quotient :=
  CategoryTheory.Quotient.lift _ (envelopeFunctor I)
    fun _ _ f g h => (envelopeFunctor_map_eq_iff I hI f g).mpr h

/-- The functor `envelopeComparison I hI` sends the class of an object `P` of the idempotent
completion to `(envelopeFunctor I).obj P`. -/
theorem envelopeComparison_obj (P : Idempotents.Karoubi (TLCat k δ)) :
    (envelopeComparison I hI).obj ((Quotient.functor (karoubiNegligibleRel k δ)).obj P) =
      (envelopeFunctor I).obj P :=
  rfl

/-- The functor `envelopeComparison I hI` sends the class of a morphism `f` of the idempotent
completion to `(envelopeFunctor I).map f`. -/
theorem envelopeComparison_map {P P' : Idempotents.Karoubi (TLCat k δ)} (f : P ⟶ P') :
    (envelopeComparison I hI).map ((Quotient.functor (karoubiNegligibleRel k δ)).map f) =
      (envelopeFunctor I).map f :=
  rfl

/-- The functor `envelopeComparison I hI` is faithful. -/
instance envelopeComparison_faithful : (envelopeComparison I hI).Faithful where
  map_injective {X Y} a b h := by
    obtain ⟨f, rfl⟩ := (Quotient.functor (karoubiNegligibleRel k δ)).map_surjective a
    obtain ⟨g, rfl⟩ := (Quotient.functor (karoubiNegligibleRel k δ)).map_surjective b
    exact CategoryTheory.Quotient.sound _ ((envelopeFunctor_map_eq_iff I hI f g).mp h)

/-- The functor `envelopeComparison I hI` is full. -/
instance envelopeComparison_full : (envelopeComparison I hI).Full where
  map_surjective {X Y} g := by
    obtain ⟨f, hf⟩ := (envelopeFunctor I).map_surjective (X := X.as) (Y := Y.as) g
    exact ⟨(Quotient.functor (karoubiNegligibleRel k δ)).map f, hf⟩

/-- The functor `envelopeComparison I hI` is additive. -/
instance envelopeComparison_additive : (envelopeComparison I hI).Additive where
  map_add {X Y} {a b} := by
    obtain ⟨f, rfl⟩ := (Quotient.functor (karoubiNegligibleRel k δ)).map_surjective a
    obtain ⟨g, rfl⟩ := (Quotient.functor (karoubiNegligibleRel k δ)).map_surjective b
    rw [← Functor.map_add]
    exact (envelopeFunctor I).map_add

/-- The functor `envelopeComparison I hI` is `k`-linear. -/
instance envelopeComparison_linear : (envelopeComparison I hI).Linear k where
  map_smul {X Y} a c := by
    obtain ⟨f, rfl⟩ := (Quotient.functor (karoubiNegligibleRel k δ)).map_surjective a
    have h : c • (Quotient.functor (karoubiNegligibleRel k δ)).map f =
        (Quotient.functor (karoubiNegligibleRel k δ)).map (c • f) := rfl
    rw [h]
    exact envelopeFunctor_map_smul I c f

include hI in
/-- The unit object of the quotient of the additive envelope by the matrices with negligible
entries is not a zero object: the identity of the object `0` of the Temperley–Lieb category has
trace `1`, so it is not negligible. -/
theorem id_tensorUnit_envelopeQuotient_ne_zero : 𝟙 (𝟙_ I.Quotient) ≠ 0 := by
  intro h
  have h1 : I.quotientFunctor.map (𝟙 (𝟙_ (Mat_ (Idempotents.Karoubi (TLCat k δ))))) =
      I.quotientFunctor.map 0 :=
    (I.quotientFunctor.map_id _).trans (h.trans (I.quotientFunctor.map_zero _ _).symm)
  have h2 := (hI _).mp ((I.quotientFunctor_map_eq_iff _ _).mp h1) PUnit.unit PUnit.unit
  rw [sub_zero, Mat_.id_apply_self] at h2
  have h3 : markovTrace k δ 0 (𝟙 (TLCat.obj k δ 0) ≫ 𝟙 (TLCat.obj k δ 0)) = 0 := h2 (𝟙 _)
  rw [Category.comp_id] at h3
  have h4 : markovTrace k δ 0 1 = 1 := by rw [markovTrace_one, pow_zero]
  exact one_ne_zero (h4.symm.trans h3)

section Members

variable (M : Mat_ (Idempotents.Karoubi (TLCat k δ)))

/-- The class of the inclusion of a member of a family into the family. -/
noncomputable def quotientIncl (m : M.ι) :
    (envelopeFunctor I).obj (M.X m) ⟶ I.quotientFunctor.obj M :=
  I.quotientFunctor.map (Mat_.memberIncl M m)

/-- The class of the projection of a family to one of its members. -/
noncomputable def quotientProj (m : M.ι) :
    I.quotientFunctor.obj M ⟶ (envelopeFunctor I).obj (M.X m) :=
  I.quotientFunctor.map (Mat_.memberProj M m)

/-- In the quotient of the additive envelope, the classes of the projections of a family to its
members, each followed by the class of the inclusion of the member, add up to the identity of the
family. -/
theorem sum_quotientProj_quotientIncl :
    ∑ m, quotientProj I M m ≫ quotientIncl I M m = 𝟙 (I.quotientFunctor.obj M) := by
  have h : ∀ m, quotientProj I M m ≫ quotientIncl I M m =
      I.quotientFunctor.map (Mat_.memberProj M m ≫ Mat_.memberIncl M m) :=
    fun m => (I.quotientFunctor.map_comp _ _).symm
  rw [Finset.sum_congr rfl fun m _ => h m, ← I.quotientFunctor.map_sum,
    Mat_.sum_memberProj_memberIncl]
  exact I.quotientFunctor.map_id _

end Members

section Schur

variable (s : ℕ) (hΔ : ∀ l : ℕ, l < s → (Polynomial.Chebyshev.S k l).eval δ ≠ 0)
  (hs : (Polynomial.Chebyshev.S k s).eval δ = 0)

include hI hΔ hs in
/-- **The Schur family of the quotient of the additive envelope.** If the Chebyshev values
`Δ 0, …, Δ (s - 1)` at the loop value are not zero and `Δ s` vanishes, then in the quotient of
the additive envelope of the idempotent completion by the matrices with negligible entries the
images of the Jones–Wenzl idempotents on fewer than `s` strands form a Hom-orthogonal family of
nonzero objects with scalar endomorphisms, and every object is a finite direct sum of members of
the family. -/
theorem envelopeQuotient_schur :
    ∃ _ : HomOrthogonal (fun i : Fin s => (envelopeFunctor I).obj (jwKaroubi k δ i)),
      (∀ (i : Fin s) (g : (envelopeFunctor I).obj (jwKaroubi k δ i) ⟶
          (envelopeFunctor I).obj (jwKaroubi k δ i)), ∃ a : k, g = a • 𝟙 _) ∧
      (∀ i : Fin s, 𝟙 ((envelopeFunctor I).obj (jwKaroubi k δ i)) ≠ 0) ∧
      ∀ Y : I.Quotient, Nonempty (Decomposition
        (fun i : Fin s => (envelopeFunctor I).obj (jwKaroubi k δ i)) Y) := by
  obtain ⟨o, hsc, hne, hdec⟩ := karoubiQuotient_schur k δ s hΔ hs
  let Q := Quotient.functor (karoubiNegligibleRel k δ)
  let Φ := envelopeComparison I hI
  have o' : HomOrthogonal (fun i : Fin s => Φ.obj (Q.obj (jwKaroubi k δ i))) :=
    fun i j hij => ⟨fun g h => by
      obtain ⟨g', rfl⟩ := Φ.map_surjective g
      obtain ⟨h', rfl⟩ := Φ.map_surjective h
      rw [o.eq_zero hij g', o.eq_zero hij h']⟩
  have hsc' : ∀ (i : Fin s) (g : Φ.obj (Q.obj (jwKaroubi k δ i)) ⟶
      Φ.obj (Q.obj (jwKaroubi k δ i))), ∃ a : k, g = a • 𝟙 _ := fun i g => by
    obtain ⟨g', rfl⟩ := Φ.map_surjective g
    obtain ⟨a, ha⟩ := hsc i g'
    exact ⟨a, by rw [ha, Φ.map_smul, Φ.map_id]⟩
  have hne' : ∀ i : Fin s, 𝟙 (Φ.obj (Q.obj (jwKaroubi k δ i))) ≠ 0 := fun i h =>
    hne i (Φ.map_injective (by rw [Φ.map_id, Φ.map_zero]; exact h))
  refine ⟨o', hsc', hne', fun Y => ?_⟩
  let M : Mat_ (Idempotents.Karoubi (TLCat k δ)) := Y.as
  choose D _ using fun m : M.ι => (hdec (Q.obj (M.X m))).elim
    fun D => (⟨D, trivial⟩ : ∃ _ : Decomposition _ _, True)
  obtain ⟨inc, prj, h⟩ : ∃ (inc : ∀ m, Φ.obj (Q.obj (M.X m)) ⟶ Y)
      (prj : ∀ m, Y ⟶ Φ.obj (Q.obj (M.X m))), ∑ m, prj m ≫ inc m = 𝟙 Y :=
    ⟨quotientIncl I M, quotientProj I M, sum_quotientProj_quotientIncl I M⟩
  refine Decomposition.nonempty_of_sum_comp_eq_id o' hsc' (T := Σ m : M.ι, Fin (D m).n)
    (fun t => (D t.1).idx t.2) (fun t => prj t.1 ≫ Φ.map ((D t.1).π t.2))
    (fun t => Φ.map ((D t.1).ι t.2) ≫ inc t.1) ?_
  have h3 : ∀ m : M.ι, ∑ j : Fin (D m).n,
      (prj m ≫ Φ.map ((D m).π j)) ≫ Φ.map ((D m).ι j) ≫ inc m = prj m ≫ inc m := fun m => by
    have h4 : ∀ j : Fin (D m).n, (prj m ≫ Φ.map ((D m).π j)) ≫ Φ.map ((D m).ι j) ≫ inc m =
        prj m ≫ Φ.map ((D m).π j ≫ (D m).ι j) ≫ inc m :=
      fun j => by rw [Φ.map_comp]; simp only [Category.assoc]
    rw [Finset.sum_congr rfl fun j _ => h4 j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← Φ.map_sum, (D m).total, Φ.map_id, Category.id_comp]
  rw [Fintype.sum_sigma]
  exact (Finset.sum_congr rfl fun m _ => h3 m).trans h

include hI hΔ hs in
/-- If the Chebyshev values `Δ 0, …, Δ (s - 1)` at the loop value are not zero and `Δ s`
vanishes, the image of the Jones–Wenzl idempotent on `s` strands is a zero object of the quotient
of the additive envelope by the matrices with negligible entries. -/
theorem isZero_envelopeFunctor_obj_jwKaroubi :
    Limits.IsZero ((envelopeFunctor I).obj (jwKaroubi k δ s)) :=
  (envelopeComparison I hI).map_isZero (isZero_functor_obj_jwKaroubi k δ s hΔ hs)

end Schur

section Fusion

/-- In the additive envelope, the tensor product of two one-member families is the one-member
family of the tensor product. -/
noncomputable def embeddingTensorIso (P P' : Idempotents.Karoubi (TLCat k δ)) :
    (Mat_.embedding _).obj P ⊗ (Mat_.embedding _).obj P' ≅
      (Mat_.embedding _).obj (karoubiTensor P P') :=
  Mat_.monoIso (M := Mat_.tensorObj ((Mat_.embedding _).obj P) ((Mat_.embedding _).obj P'))
    (N := (Mat_.embedding _).obj (karoubiTensor P P'))
    (fun _ => PUnit.unit) (fun _ => (PUnit.unit, PUnit.unit)) (fun _ => 𝟙 (karoubiTensor P P'))
    (fun _ => 𝟙 (karoubiTensor P P'))
    (fun _ => ⟨rfl, (Category.comp_id _).trans (Category.comp_id _)⟩)
    (fun _ => ⟨rfl, (Category.comp_id _).trans (Category.comp_id _)⟩)

/-- The tensor product of the images of two objects of the idempotent completion is the image
of their tensor product. -/
noncomputable def envelopeFunctorTensorIso (P P' : Idempotents.Karoubi (TLCat k δ)) :
    (envelopeFunctor I).obj P ⊗ (envelopeFunctor I).obj P' ≅
      (envelopeFunctor I).obj (karoubiTensor P P') :=
  I.quotientFunctor.mapIso (embeddingTensorIso P P')

include hI in
/-- **The fusion rules in the quotient of the additive envelope.** If the Chebyshev values
`Δ 0, …, Δ n` at the loop value are not zero and `Δ (n + 1)` vanishes, with `n ≥ 1`, then for
`a, b ≤ n` the tensor product of the images of the Jones–Wenzl idempotents on `a` and on `b`
strands is the direct sum of the images of those on `c` strands, each once, over the `c` with
`|a - b| ≤ c ≤ min (a + b, 2 n - a - b)` and `c ≡ a + b` modulo `2`. -/
theorem envelopeQuotient_fusion (n : ℕ) (hn : 1 ≤ n)
    (hΔ : ∀ l : ℕ, l < n + 1 → (Polynomial.Chebyshev.S k l).eval δ ≠ 0)
    (hs : (Polynomial.Chebyshev.S k (n + 1 : ℕ)).eval δ = 0) (a b : ℕ) (ha : a ≤ n)
    (hb : b ≤ n) :
    ∃ B : Limits.Bicone
        (fun c : {c : ℕ // |(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
            (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (n : ℤ) - (a : ℤ) - (b : ℤ)) ∧
            (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2]} =>
          (envelopeFunctor I).obj (jwKaroubi k δ c.1)),
      Nonempty B.IsBilimit ∧
        Nonempty ((envelopeFunctor I).obj (jwKaroubi k δ a) ⊗
          (envelopeFunctor I).obj (jwKaroubi k δ b) ≅ B.pt) := by
  obtain ⟨o, hsc, hne, hdec⟩ := karoubiQuotient_schur k δ (n + 1) hΔ hs
  obtain ⟨⟨B, ⟨hB⟩, ⟨e⟩⟩, -⟩ := fusion_rules_of_schur n hn hΔ o hsc hne hdec
    (isZero_functor_obj_jwKaroubi k δ (n + 1) hΔ hs) a b ha hb
  have hfin : Finite {c : ℕ // |(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
      (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (n : ℤ) - (a : ℤ) - (b : ℤ)) ∧
      (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2]} :=
    Finite.of_injective (fun c => (⟨c.1, by have := c.2.2.1; omega⟩ : Fin (a + b + 1)))
      fun c c' h => Subtype.ext (congrArg Fin.val h)
  exact ⟨(envelopeComparison I hI).mapBicone B, ⟨Limits.isBilimitOfPreserves _ hB⟩,
    ⟨envelopeFunctorTensorIso I _ _ ≪≫ (envelopeComparison I hI).mapIso e⟩⟩

end Fusion


end TemperleyLiebB
