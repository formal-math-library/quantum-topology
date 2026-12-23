/-
The internal clasps of the B2 spider.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.EndomorphismTrace
import Canon.Lemmas.Skein.Spider.B2.Basis
import Canon.Lemmas.Skein.Spider.B2.Clasp
import Canon.Lemmas.Skein.Spider.B2.Encode

/-!
# Internal clasps of the B2 spider

An internal clasp is a non-zero idempotent on a word that annihilates every web from a word of lower
weight.  Every word has exactly one, the projection to the top irreducible summand of its
representation.  What the internal clasps at the words of a joined word annihilate are the
combinations of webs with a partly convex clasp.  So the clasped web space, which is the quotient by
these, is the image of the internal clasps.

## Main definitions and results

* `Skein.B2.IsInternalClasp`: the internal clasps.
* `Skein.B2.existsUnique_isInternalClasp`: every word has exactly one.
* `Skein.B2.span_partlyConvexWebs_eq_ker`: what they annihilate.
* `Skein.B2.exists_equiv_range_atWords`: the clasped web space as a subspace.
-/

open CategoryTheory MonoidalCategory FurtherNotions.B2Clasp QuantumGroup

namespace Skein.B2

open PlanarWebCategory PlanarWebSignature

variable {K : Type} [Field K] {q : Kˣ}

/-- An internal clasp of the word `s`: a non-zero idempotent that annihilates every web from a word
of lower weight. -/
structure IsInternalClasp {s : List signature.Colour} (p : ofWord q s ⟶ ofWord q s) : Prop where
  ne_zero : p ≠ 0
  comp_self : p ≫ p = p
  comp_eq_zero {t : List signature.Colour} (h : IsLower s t) (z : ofWord q t ⟶ ofWord q s) :
    z ≫ p = 0

variable [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- An internal clasp is the projection to the top irreducible summand. -/
theorem IsInternalClasp.eq_preimage {Φ : SpiderFunctor q} [Φ.functor.Full] [Φ.functor.Faithful]
    {s : List signature.Colour} {π : Φ.functor.obj (ofWord q s) ⟶ simpleRep q (weight s)}
    {ι : simpleRep q (weight s) ⟶ Φ.functor.obj (ofWord q s)} (h1 : ι ≫ π = 𝟙 _)
    (h0 : ∀ (t : List signature.Colour) (v : ofWord q s ⟶ ofWord q t),
      ¬ WeightLE (weight s) (weight t) → ι ≫ Φ.functor.map v = 0)
    (hlow : 𝟙 (ofWord q s) - Φ.functor.preimage (π ≫ ι) ∈
      Submodule.span K (lowerEnds (relations q) IsLower s)) {p : ofWord q s ⟶ ofWord q s}
    (hp : IsInternalClasp p) : p = Φ.functor.preimage (π ≫ ι) := by
  set e := Φ.functor.preimage (π ≫ ι) with he
  have hFe : Φ.functor.map e = π ≫ ι := Φ.functor.map_preimage _
  -- the rest of the identity is annihilated on both sides
  have h2 : (𝟙 (ofWord q s) - e) ≫ p = 0 := by
    refine (Submodule.span_le (p := LinearMap.ker (Linear.rightComp K (ofWord q s) p))).2 ?_ hlow
    rintro _ ⟨t, u, v, ht, rfl⟩
    change (u ≫ v) ≫ p = 0
    rw [Category.assoc, hp.comp_eq_zero ht, Limits.comp_zero]
  have h3 : ι ≫ Φ.functor.map (p ≫ (𝟙 (ofWord q s) - e)) = 0 := by
    refine (Submodule.span_le (p := LinearMap.ker (Linear.leftComp K _ ι ∘ₗ
      Φ.functor.mapLinearMap K ∘ₗ Linear.leftComp K (ofWord q s) p))).2 ?_ hlow
    rintro _ ⟨t, u, v, ht, rfl⟩
    change ι ≫ Φ.functor.map (p ≫ u ≫ v) = 0
    rw [← Category.assoc p, Functor.map_comp, ← Category.assoc, h0 t _ ht.not_weightLE,
      Limits.zero_comp]
  rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at h2
  rw [Preadditive.comp_sub, Category.comp_id, Functor.map_sub, Preadditive.comp_sub, sub_eq_zero,
    Functor.map_comp, hFe] at h3
  -- Schur's lemma
  obtain ⟨c, hc⟩ : ∃ c : K, ι ≫ Φ.functor.map p ≫ π = c • 𝟙 (simpleRep q (weight s)) := by
    obtain ⟨c, hc⟩ := exists_smul_of_linearMap_simpleModule (k := K) (q := q)
      CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1 hq.out (x := fun i => weight s i)
      (fun i => Int.natCast_nonneg _) { (ι ≫ Φ.functor.map p ≫ π).1 with
        map_smul' := fun a v => LinearMap.congr_fun ((ι ≫ Φ.functor.map p ≫ π).2 a) v }
    exact ⟨c, Hopf.FDRep.hom_ext (LinearMap.ext fun v => hc v)⟩
  have h4 : p = c • e := Φ.functor.map_injective (by
    have := congrArg (· ≫ ι) hc
    simp only [Category.assoc] at this
    rw [h2, Functor.map_comp, hFe, Category.assoc, h3, this]
    simp [hFe])
  have h5 : e ≫ e = e := Φ.functor.map_injective (by simp [hFe, reassoc_of% h1])
  have h6 : e ≠ 0 := fun h => hp.ne_zero (by rw [h4, h, smul_zero])
  have h7 := hp.comp_self
  rw [h4, Linear.smul_comp, Linear.comp_smul, h5, smul_smul] at h7
  have h8 : c * c = c := smul_left_injective K h6 h7
  have h9 : c ≠ 0 := fun h => hp.ne_zero (by rw [h4, h, zero_smul])
  rw [h4, mul_left_cancel₀ h9 (h8.trans (mul_one c).symm), one_smul]

/-- The irreducible modules are not zero. -/
theorem id_simpleRep_ne_zero (x : Fin 2 → ℕ) : 𝟙 (simpleRep q x) ≠ 0 := fun h => by
  have := isSimpleModule_simpleModule (wt := CartanDatum.typeB2.weight fun i => (x i : ℤ))
    (Uq.serreDatum_wt_ne_one (k := K) hq.out (LatticeDatum.separates_rootLattice _
      CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1))
  obtain ⟨v, hv⟩ := @exists_ne _ (IsSimpleModule.nontrivial (Uq K q (RootDatum.rootLattice
    CartanDatum.typeB2)) (SimpleModule q (RootDatum.rootLattice CartanDatum.typeB2)
      (CartanDatum.typeB2.weight fun i => (x i : ℤ)))) 0
  exact hv (LinearMap.congr_fun (congrArg Subtype.val h) v)

/-- The top projection at a word is an internal clasp. -/
theorem isInternalClasp_preimage {Φ : SpiderFunctor q} [Φ.functor.Full] [Φ.functor.Faithful]
    {s : List signature.Colour} {π : Φ.functor.obj (ofWord q s) ⟶ simpleRep q (weight s)}
    {ι : simpleRep q (weight s) ⟶ Φ.functor.obj (ofWord q s)} (h1 : ι ≫ π = 𝟙 _)
    (h0 : ∀ (t : List signature.Colour) (v : ofWord q t ⟶ ofWord q s),
      ¬ WeightLE (weight s) (weight t) → Φ.functor.map v ≫ π = 0) :
    IsInternalClasp (Φ.functor.preimage (π ≫ ι)) where
  ne_zero h := id_simpleRep_ne_zero (weight s) (by
    have h := congrArg (fun f => ι ≫ Φ.functor.map f ≫ π) h
    simpa [h1, reassoc_of% h1] using h)
  comp_self := Φ.functor.map_injective (by simp [reassoc_of% h1])
  comp_eq_zero h z := Φ.functor.map_injective (by
    have h := h0 _ z h.not_weightLE
    simp [reassoc_of% h])

/-- Every word has exactly one internal clasp. -/
theorem existsUnique_isInternalClasp (h2 : (2 : K) ≠ 0) (s : List signature.Colour) :
    ∃! p : ofWord q s ⟶ ofWord q s, IsInternalClasp p := by
  obtain ⟨_, _⟩ : (interpretation q).functor.Full ∧ (interpretation q).functor.Faithful :=
    full_and_faithful_of_code exists_code_nonElliptic
  obtain ⟨π, ι, h1, h0, h0', hlow⟩ := exists_topSummand (interpretation q) h2 s
  exact ⟨_, isInternalClasp_preimage h1 h0, fun p hp => hp.eq_preimage h1 h0' hlow⟩

/-- **The internal clasps at the words of a joined word annihilate exactly the combinations of webs
with a partly convex clasp.** -/
theorem span_partlyConvexWebs_eq_ker (h2 : (2 : K) ≠ 0)
    {p : ∀ s : List signature.Colour, ofWord q s ⟶ ofWord q s} (hp : ∀ s, IsInternalClasp (p s))
    (C : List (List signature.Colour)) :
    Submodule.span K (partlyConvexWebs q C) =
      LinearMap.ker (Linear.rightComp K (𝟙_ (Spider q)) (atWords p C)) := by
  obtain ⟨_, _⟩ : (interpretation q).functor.Full ∧ (interpretation q).functor.Faithful :=
    full_and_faithful_of_code exists_code_nonElliptic
  choose π ι h1 h0 h0' hlow using exists_topSummand (interpretation q) h2
  obtain rfl : p = fun s => (interpretation q).functor.preimage (π s ≫ ι s) :=
    funext fun s => (hp s).eq_preimage (h1 s) (h0' s) (hlow s)
  refine le_antisymm (Submodule.span_le.2 fun w hw => ?_) fun w hw => ?_
  · have hw' : (interpretation q).functor.map w ≫ topProj (interpretation q).functor π C = 0 :=
      map_topProj_eq_zero (P := fun s t => ¬ WeightLE (weight s) (weight t))
        (fun s t hst v => h0 s t v hst) hw
    refine (interpretation q).functor.map_injective ?_
    change (interpretation q).functor.map (w ≫ atWords _ C) = (interpretation q).functor.map 0
    rw [Functor.map_comp, map_atWords fun s => (interpretation q).functor.map_preimage _,
      ← Category.assoc, hw', Limits.zero_comp, Functor.map_zero]
  · have hw' : w ≫ atWords (fun s => (interpretation q).functor.preimage (π s ≫ ι s)) C = 0 := hw
    have hw2 : w = w ≫ (𝟙 _ - atWords
        (fun s => (interpretation q).functor.preimage (π s ≫ ι s)) C) := by
      rw [Preadditive.comp_sub, hw', sub_zero, Category.comp_id]
    rw [hw2]
    exact comp_mem_span_cutWebs (P := fun s t => ¬ WeightLE (weight s) (weight t)) w
      (id_sub_atWords_mem_span_cutWebs (fun s =>
        Submodule.span_mono (lowerEnds_isLower_subset s) (hlow s)) C)

/-- **The clasped web space as a subspace.**  The internal clasps at the words of `C` identify the
clasped web space with their image in the web space. -/
theorem exists_equiv_range_atWords (h2 : (2 : K) ≠ 0)
    {p : ∀ s : List signature.Colour, ofWord q s ⟶ ofWord q s} (hp : ∀ s, IsInternalClasp (p s))
    (C : List (List signature.Colour)) :
    ∃ e : ClaspedWebSpace q C ≃ₗ[K]
        LinearMap.range (Linear.rightComp K (𝟙_ (Spider q)) (atWords p C)),
      ∀ w : 𝟙_ (Spider q) ⟶ ofWord q C.flatten,
        (e (Submodule.Quotient.mk w) : 𝟙_ (Spider q) ⟶ ofWord q C.flatten) = w ≫ atWords p C :=
  ⟨(Submodule.quotEquivOfEq _ _ (span_partlyConvexWebs_eq_ker h2 hp C)).trans
    (LinearMap.quotKerEquivRange _), fun _ => rfl⟩

end Skein.B2
