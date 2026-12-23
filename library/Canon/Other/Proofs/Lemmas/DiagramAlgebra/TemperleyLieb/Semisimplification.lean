import Canon.Other.Proofs.Lemmas.Category.Splitting.Inverse
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.SplittingFamily
import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-!
# Quotients of the idempotent completion of the Temperley–Lieb category by negligible morphisms

Idempotents that split the category up to negligible morphisms give splitting families in the
semisimplification and in the idempotent completion of the quotient by negligible morphisms, and
make the algebras modulo negligible elements semisimple.
-/

noncomputable section

universe u

namespace Canon

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits MonoidalCategory

namespace TL

section Ring

variable {R : Type u} [CommRing R] (δ : R)

/-- The functor induced by the projection onto the quotient on the idempotent completions. -/
abbrev karoubiNegligibleFunctor : Karoubi (TLCat δ) ⥤ Karoubi (NegligibleQuotient δ) :=
  (functorExtension₂ (TLCat δ) (NegligibleQuotient δ)).obj (negligibleFunctor δ)

instance : (karoubiNegligibleFunctor δ).Additive where
  map_add {_ _} f g := Karoubi.hom_ext _ _ ((negligibleFunctor δ).map_add (f := f.f) (g := g.f))

instance : (karoubiNegligibleFunctor δ).Linear R where
  map_smul f r := Karoubi.hom_ext _ _ ((negligibleFunctor δ).map_smul r f.f)

instance : (karoubiNegligibleFunctor δ).Full where
  map_surjective {P Q} g := by
    obtain ⟨x, hx⟩ := (negligibleFunctor δ).map_surjective g.f
    refine ⟨⟨P.p ≫ x ≫ Q.p, by simp⟩, Karoubi.hom_ext _ _ ?_⟩
    show (negligibleFunctor δ).map (P.p ≫ x ≫ Q.p) = g.f
    rw [Functor.map_comp, Functor.map_comp, hx]
    exact g.comm

variable {δ}

/-- Two morphisms agree modulo negligibles exactly when their difference is negligible. -/
theorem negligibleFunctor_map_eq_iff {X Y : TLCat δ} (f g : X ⟶ Y) :
    (negligibleFunctor δ).map f = (negligibleFunctor δ).map g ↔ IsNegligible (f - g) :=
  CategoryTheory.Quotient.functor_map_eq_iff (negligibleRel δ) f g

/-- A morphism of the idempotent completion maps to zero exactly when it is negligible. -/
theorem karoubiNegligibleFunctor_map_eq_zero_iff {P Q : Karoubi (TLCat δ)} (g : P ⟶ Q) :
    (karoubiNegligibleFunctor δ).map g = 0 ↔ IsNegligible g.f := by
  rw [Karoubi.hom_ext_iff]
  show (negligibleFunctor δ).map g.f = 0 ↔ _
  rw [← Functor.map_zero (negligibleFunctor δ), negligibleFunctor_map_eq_iff, sub_zero]

/-- Two morphisms of the Karoubian envelope agree in the semisimplification exactly when each
entry of their difference is negligible. -/
theorem semisimplificationFunctor_map_eq_iff {P Q : Karoubi (Mat_ (TLCat δ))} (f g : P ⟶ Q) :
    (semisimplificationFunctor δ).map f = (semisimplificationFunctor δ).map g ↔
      ∀ i j, IsNegligible (f.f i j - g.f i j) :=
  CategoryTheory.Quotient.functor_map_eq_iff (karoubiNegligibleRel δ) f g

/-- A morphism of the Karoubian envelope vanishes in the semisimplification exactly when each of
its entries is negligible. -/
theorem semisimplificationFunctor_map_eq_zero_iff {P Q : Karoubi (Mat_ (TLCat δ))} (g : P ⟶ Q) :
    (semisimplificationFunctor δ).map g = 0 ↔ ∀ i j, IsNegligible (g.f i j) := by
  rw [← Functor.map_zero (semisimplificationFunctor δ), semisimplificationFunctor_map_eq_iff]
  exact forall₂_congr fun i j => iff_of_eq (congrArg _ (sub_zero (g.f i j)))

variable (δ)

/-- The idempotent completion inside the Karoubian envelope, as formal sums of one summand. -/
abbrev karoubiEmbedding : Karoubi (TLCat δ) ⥤ Karoubi (Mat_ (TLCat δ)) :=
  (functorExtension₂ (TLCat δ) (Mat_ (TLCat δ))).obj (Mat_.embedding (TLCat δ))

instance : (karoubiEmbedding δ).Additive where
  map_add {_ _} _ _ := Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun _ _ => rfl)

instance : (karoubiEmbedding δ).Linear R where
  map_smul _ _ := Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun _ _ => rfl)

instance : (karoubiEmbedding δ).Full where
  map_surjective {P Q} g := by
    obtain ⟨x, hx⟩ := (Mat_.embedding (TLCat δ)).map_surjective g.f
    refine ⟨⟨P.p ≫ x ≫ Q.p, by simp⟩, Karoubi.hom_ext _ _ ?_⟩
    show (Mat_.embedding (TLCat δ)).map (P.p ≫ x ≫ Q.p) = g.f
    rw [Functor.map_comp, Functor.map_comp, hx]
    exact g.comm

/-- The image of an object of the idempotent completion in the semisimplification. -/
abbrev imageFunctor : Karoubi (TLCat δ) ⥤ Semisimplification δ :=
  karoubiEmbedding δ ⋙ semisimplificationFunctor δ

variable {δ}

/-- A morphism of the idempotent completion vanishes in the semisimplification exactly when it is
negligible. -/
theorem imageFunctor_map_eq_zero_iff {P Q : Karoubi (TLCat δ)} (g : P ⟶ Q) :
    (imageFunctor δ).map g = 0 ↔ IsNegligible g.f :=
  (semisimplificationFunctor_map_eq_zero_iff _).trans
    ⟨fun h => h PUnit.unit PUnit.unit, fun h _ _ => h⟩

/-- A matrix product through a formal sum of one summand is the product of two entries. -/
theorem comp_apply_of_forall_eq {M N L : Mat_ (TLCat δ)} (f : M ⟶ N) (g : N ⟶ L) (i : M.ι)
    (k : L.ι) (j : N.ι) (hN : ∀ j', j' = j) : (f ≫ g) i k = f i j ≫ g j k :=
  (Mat_.comp_apply f g i k).trans <|
    Finset.sum_eq_single j (fun j' _ h => absurd (hN j') h) fun h => absurd (Finset.mem_univ j) h

/-- The images multiply as the idempotents are juxtaposed. -/
def tensorIso (P Q : Karoubi (TLCat δ)) :
    (imageFunctor δ).obj P ⊗ (imageFunctor δ).obj Q ≅ (imageFunctor δ).obj (P ⊗ Q) :=
  (semisimplificationFunctor δ).mapIso
    (X := (karoubiEmbedding δ).obj P ⊗ (karoubiEmbedding δ).obj Q)
    (Y := (karoubiEmbedding δ).obj (P ⊗ Q))
    { hom := ⟨fun _ _ => (P ⊗ Q).p, Mat_.hom_ext _ _ fun i j =>
        (comp_apply_of_forall_eq _ _ i j i fun _ =>
            Subsingleton.elim (α := PUnit × PUnit) _ _).trans <|
          (congrArg (_ ≫ ·) (comp_apply_of_forall_eq _ _ i j j fun _ => rfl)).trans <|
            (congrArg (_ ≫ ·) (P ⊗ Q).idem).trans (P ⊗ Q).idem⟩
      inv := ⟨fun _ _ => (P ⊗ Q).p, Mat_.hom_ext _ _ fun i j =>
        (comp_apply_of_forall_eq _ _ i j i fun _ => rfl).trans <|
          (congrArg (_ ≫ ·) (comp_apply_of_forall_eq _ _ i j j fun _ =>
              Subsingleton.elim (α := PUnit × PUnit) _ _)).trans <|
            (congrArg (_ ≫ ·) (P ⊗ Q).idem).trans (P ⊗ Q).idem⟩
      hom_inv_id := Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun i j =>
        (comp_apply_of_forall_eq _ _ i j PUnit.unit fun _ => rfl).trans (P ⊗ Q).idem)
      inv_hom_id := Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun i j =>
        (comp_apply_of_forall_eq _ _ i j (PUnit.unit, PUnit.unit) fun _ => rfl).trans
          (P ⊗ Q).idem) }

end Ring

section Field

variable {K : Type u} [Field K] {δ : K} {ι : Type*} {d : ι → ℕ}
  {f : ∀ j, TemperleyLieb δ (d j)}

namespace IsSplittingIdempotents

/-- Splitting idempotents give a splitting family of the semisimplification. -/
theorem isSplittingFamily_semisimplification (h : IsSplittingIdempotents f)
    (hf : ∀ j, IsIdempotentElem (f j)) :
    IsSplittingFamily K fun j => (imageFunctor δ).obj (idempotentObj (f j) (hf j)) :=
  h.isSplittingFamily_map hf _ imageFunctor_map_eq_zero_iff fun Y => by
    classical
    let E := fun a => (karoubiEmbedding δ).obj
      ((toKaroubi (TLCat δ)).obj (TLCat.of δ (Y.as.X.X a).n))
    let u : ∀ a, Y.as ⟶ E a := fun a => ⟨fun i _ => Y.as.p i a, Mat_.hom_ext _ _ fun i q => by
      refine (congrFun (congrFun (Category.assoc _ _ _).symm i) q).trans
        ((comp_apply_of_forall_eq _ _ i q q fun _ => rfl).trans ?_)
      exact (Category.comp_id _).trans
        ((Mat_.comp_apply _ _ i q).trans
          ((Mat_.comp_apply _ _ i a).symm.trans (congrFun (congrFun Y.as.idem i) a)))⟩
    let v : ∀ a, E a ⟶ Y.as := fun a => ⟨fun _ j => Y.as.p a j, Mat_.hom_ext _ _ fun q j => by
      refine (comp_apply_of_forall_eq _ _ q j q fun _ => rfl).trans ?_
      exact (Category.id_comp _).trans
        ((Mat_.comp_apply _ _ q j).trans
          ((Mat_.comp_apply _ _ a j).symm.trans (congrFun (congrFun Y.as.idem a) j)))⟩
    refine ⟨Y.as.X.ι, inferInstance, fun a => (Y.as.X.X a).n,
      fun a => (semisimplificationFunctor δ).map (u a),
      fun a => (semisimplificationFunctor δ).map (v a), ?_⟩
    refine ((Finset.sum_congr rfl fun a _ =>
      ((semisimplificationFunctor δ).map_comp (u a) (v a)).symm).trans
        ((semisimplificationFunctor δ).map_sum _ _).symm).trans ?_
    refine (congrArg (semisimplificationFunctor δ).map ?_).trans
      ((semisimplificationFunctor δ).map_id Y.as)
    refine Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun i k => ?_)
    refine (congrFun (congrFun (Karoubi.sum_hom _ _) i) k).trans
      ((congrFun (Finset.sum_apply i _ _) k).trans ((Finset.sum_apply k _ _).trans ?_))
    refine (Finset.sum_congr rfl fun a _ => (congrFun (congrFun (Karoubi.comp_f (u a) (v a)) i)
      k).trans (comp_apply_of_forall_eq (u a).f (v a).f i k PUnit.unit fun _ => rfl)).trans ?_
    exact (Mat_.comp_apply _ _ i k).symm.trans (congrFun (congrFun Y.as.idem i) k)

/-- Splitting idempotents give a splitting family of the idempotent completion modulo
negligibles. -/
theorem isSplittingFamily_karoubi (h : IsSplittingIdempotents f)
    (hf : ∀ j, IsIdempotentElem (f j)) :
    IsSplittingFamily K fun j => (karoubiNegligibleFunctor δ).obj (idempotentObj (f j) (hf j)) :=
  h.isSplittingFamily_map hf _ karoubiNegligibleFunctor_map_eq_zero_iff fun Y => by
    have e : (toKaroubi (NegligibleQuotient δ)).obj Y.X =
        (karoubiNegligibleFunctor δ).obj ((toKaroubi (TLCat δ)).obj (TLCat.of δ Y.X.as.n)) :=
      Karoubi.ext rfl (by
        show 𝟙 _ ≫ eqToHom _ = eqToHom _ ≫ (negligibleFunctor δ).map (𝟙 _)
        exact (Category.id_comp _).trans ((congrArg (eqToHom _ ≫ ·)
          ((negligibleFunctor δ).map_id _)).trans (Category.comp_id _)).symm)
    refine ⟨Unit, inferInstance, fun _ => _, fun _ => Karoubi.decompId_i Y ≫ eqToHom e,
      fun _ => eqToHom e.symm ≫ Karoubi.decompId_p Y, ?_⟩
    rw [Fintype.sum_unique, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Karoubi.decompId]

/-- The algebras modulo negligible elements, which are the endomorphism rings of the quotient,
are semisimple. -/
theorem isSemisimpleRing_end_negligibleQuotient (h : IsSplittingIdempotents f)
    (hf : ∀ j, IsIdempotentElem (f j)) (n : ℕ) :
    IsSemisimpleRing (End ((negligibleFunctor δ).obj (TLCat.of δ n))) :=
  haveI := (h.isSplittingFamily_karoubi hf).isSemisimpleRing_end
    ((toKaroubi (NegligibleQuotient δ)).obj ((negligibleFunctor δ).obj (TLCat.of δ n)))
  let e : End ((negligibleFunctor δ).obj (TLCat.of δ n)) ≃+*
      End ((toKaroubi (NegligibleQuotient δ)).obj ((negligibleFunctor δ).obj (TLCat.of δ n))) :=
    { (Functor.FullyFaithful.ofFullyFaithful (toKaroubi (NegligibleQuotient δ))).mulEquivEnd _ with
      map_add' := fun _ _ => (toKaroubi (NegligibleQuotient δ)).map_add }
  e.symm.isSemisimpleRing

end IsSplittingIdempotents

end Field

end TL

end Canon

end
