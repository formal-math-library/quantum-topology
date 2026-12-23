import Canon.BarNatan.PlanarAlgebra
import Canon.Lemmas.Links3.Proofs.PlanarAlgebra.Composite
import Canon.Other.Proofs.Knot.Tangle.PlanarAlgebra

/-!
# Planar algebras and their morphisms

The proofs of the library ask for the laws of a planar algebra up to relations.  They hold exactly
when the relations are equivalences and the classes form a planar algebra with the induced
operations, and a morphism up to relations is one that induces a morphism of the algebras of
classes.

## Main results

* `Published3.Links.PlanarAlgebra.isPlanarAlgebra_iff`: planar algebras;
* `Published3.Links.PlanarAlgebra.isOrientedPlanarAlgebraHom_iff`: morphisms of oriented planar
  algebras.
-/

namespace Published3.Links

open BarNatan

/-- The radial diagrams are the same. -/
theorem ArcCode.toArcDiagram_radial (n : ℕ) :
    toArcDiagram (Canon.ArcCode.radial n) = ArcDiagram.radial n := by
  refine ArcDiagram.ext (fun x => ?_) rfl
  rcases x with q | y <;> rfl

/-- A planar arc diagram is radial in the one description exactly when it is in the other. -/
theorem PlanarArc.toArcDiagram_eq_radial_iff {n : ℕ}
    {D : Canon.PlanarArcDiagram (fun _ : Fin 1 => n) n} :
    (toDiagram D).toArcDiagram = ArcDiagram.radial n ↔ D.toArcCode = Canon.ArcCode.radial n := by
  rw [toArcDiagram_toDiagram, ← ArcCode.toArcDiagram_radial]
  exact ⟨fun h => ArcCode.equivDrawable.injective (Subtype.ext h), fun h => congrArg _ h⟩

namespace PlanarAlgebra

universe u v

/-- Related elements are those with one class. -/
theorem mk_eq_mk_iff {α : Type*} {r : α → α → Prop} (h : Equivalence r) {a b : α} :
    Quot.mk r a = Quot.mk r b ↔ r a b :=
  ⟨fun hab => h.eqvGen_iff.1 (Quot.eqvGen_exact hab), fun hab => Quot.sound hab⟩

/-- **Planar algebras.** Operations on representatives form a planar algebra up to relations exactly
when these are equivalences and the operations are those of a planar algebra of classes. -/
theorem isPlanarAlgebra_iff {P : ℕ → Type u} {r : ∀ n, P n → P n → Prop}
    {op : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ},
      Canon.PlanarArcDiagram k l → (∀ i, P (k i)) → P l} :
    Canon.IsPlanarAlgebra r op ↔ (∀ n, Equivalence (r n)) ∧
      ∃ A : PlanarAlgebraB fun n => Quot (r n), ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ}
        (D : Canon.PlanarArcDiagram k l) (x : ∀ i, P (k i)),
        A.op (PlanarArc.toDiagram D) (fun i => Quot.mk _ (x i)) = Quot.mk _ (op D x) := by
  constructor
  · intro h
    have hop : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : Canon.PlanarArcDiagram k l)
        (x : ∀ i, P (k i)), Quot.mk (r l) (op (PlanarArc.equiv.symm (PlanarArc.toDiagram D))
          fun i => (Quot.mk (r (k i)) (x i)).out) = Quot.mk (r l) (op D x) := by
      intro d k l D x
      rw [show PlanarArc.equiv.symm (PlanarArc.toDiagram D) = D from
        PlanarArc.equiv.symm_apply_apply D]
      exact Quot.sound (h.congr D _ _ fun i => (mk_eq_mk_iff (h.equivalence _)).1 (Quot.out_eq _))
    refine ⟨h.equivalence, ⟨fun D y => Quot.mk _ (op (PlanarArc.equiv.symm D) fun i => (y i).out),
      ?_, ?_⟩, hop⟩
    · intro k D hD x
      obtain ⟨D, rfl⟩ := PlanarArc.equiv.surjective D
      obtain ⟨x, rfl⟩ := Quot.exists_rep x
      exact (hop D fun _ => x).trans
        (Quot.sound (h.radial k D x (PlanarArc.toArcDiagram_eq_radial_iff.1 hD)))
    · intro d ks k D e ls E F hF x
      obtain ⟨D, rfl⟩ := PlanarArc.equiv.surjective D
      obtain ⟨F, rfl⟩ := PlanarArc.equiv.surjective F
      choose E' hE using fun i => PlanarArc.equiv.surjective (E i)
      obtain rfl : (fun i => PlanarArc.toDiagram (E' i)) = E := funext hE
      choose x' hx using fun i j => Quot.exists_rep (x i j)
      obtain rfl : (fun i j => Quot.mk _ (x' i j)) = x := funext fun i => funext (hx i)
      refine (hop F _).trans ((Quot.sound (h.comp F D E' x' (PlanarArc.isSubst_iff.1 hF))).trans ?_)
      exact (hop D _).symm.trans (congrArg (fun y : ∀ i, Quot (r (ks i)) => Quot.mk _
        (op (PlanarArc.equiv.symm (PlanarArc.equiv D)) fun i => (y i).out))
          (funext fun i => (hop (E' i) (x' i)).symm))
  · rintro ⟨hr, A, hA⟩
    refine ⟨hr, fun D x y hxy => (mk_eq_mk_iff (hr _)).1 ?_,
      fun n D x hD => (mk_eq_mk_iff (hr _)).1 ?_, fun C D E x hC => (mk_eq_mk_iff (hr _)).1 ?_⟩
    · rw [← hA, ← hA]
      exact congrArg _ (funext fun i => Quot.sound (hxy i))
    · rw [← hA]
      exact A.op_radial n _ (PlanarArc.toArcDiagram_eq_radial_iff.2 hD) _
    · rw [← hA, ← hA]
      refine (A.op_subst _ _ _ (PlanarArc.isSubst_iff.2 hC) fun i j => Quot.mk _ (x i j)).trans ?_
      exact congrArg _ (funext fun i => hA (E i) (x i))

/-- Every family of strings of in and out symbols is given by lists. -/
theorem forall_strings {ι : Type*} {p : ∀ k : ι → ℕ, (∀ i, Fin (k i) → Bool) → Prop}
    (h : ∀ ss : ι → List Bool, p (fun i => (ss i).length) fun i => (ss i).get) (k : ι → ℕ)
    (s : ∀ i, Fin (k i) → Bool) : p k s := by
  have key : ∀ q : ι → Σ n, Fin n → Bool, p (fun i => (q i).1) fun i => (q i).2 := fun q => by
    choose ss hs using fun i => List.equivSigmaTuple.surjective (q i)
    obtain rfl : (fun i => List.equivSigmaTuple (ss i)) = q := funext hs
    exact h ss
  exact key fun i => ⟨k i, s i⟩

/-- Every string of in and out symbols is given by a list. -/
theorem forall_string {p : ∀ n : ℕ, (Fin n → Bool) → Prop}
    (h : ∀ s : List Bool, p s.length s.get) (n : ℕ) (s : Fin n → Bool) : p n s :=
  forall_strings (ι := Unit) (p := fun k s => p (k ()) (s ())) (fun ss => h (ss ())) (fun _ => n)
    fun _ => s

/-- **Morphisms of oriented planar algebras.** Let operations on representatives induce oriented
planar algebras of classes.  A family of maps is a morphism up to relations exactly when the
relations are equivalences and the maps induce a morphism of the algebras of classes. -/
theorem isOrientedPlanarAlgebraHom_iff {P : ∀ n : ℕ, (Fin n → Bool) → Type u}
    {Q : ∀ n : ℕ, (Fin n → Bool) → Type v} {r : ∀ n s, P n s → P n s → Prop}
    {r' : ∀ n s, Q n s → Q n s → Prop}
    {op : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool},
      Canon.OrientedPlanarArcDiagram s t → (∀ i, P (k i) (s i)) → P l t}
    {op' : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool},
      Canon.OrientedPlanarArcDiagram s t → (∀ i, Q (k i) (s i)) → Q l t}
    {Φ : ∀ n s, P n s → Q n s}
    {A : OrientedPlanarAlgebra fun s => Quot (r s.length s.get)}
    {B : OrientedPlanarAlgebra fun s => Quot (r' s.length s.get)}
    (hA : ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
      (D : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get)
      (x : ∀ i, P (ss i).length (ss i).get),
      A.op (PlanarArc.toOrientedDiagram D) (fun i => Quot.mk _ (x i)) = Quot.mk _ (op D x))
    (hB : ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
      (D : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get)
      (x : ∀ i, Q (ss i).length (ss i).get),
      B.op (PlanarArc.toOrientedDiagram D) (fun i => Quot.mk _ (x i)) = Quot.mk _ (op' D x)) :
    Canon.IsOrientedPlanarAlgebraHom r r' op op' Φ ↔
      (∀ n s, Equivalence (r n s)) ∧ (∀ n s, Equivalence (r' n s)) ∧
        ∃ Ψ : ∀ s : List Bool, Quot (r s.length s.get) → Quot (r' s.length s.get),
          (∀ s x, Ψ s (Quot.mk _ x) = Quot.mk _ (Φ _ _ x)) ∧ A.IsMorphism B Ψ := by
  constructor
  · intro h
    refine ⟨h.equivalence, h.equivalence', fun s => Quot.map (Φ _ _) h.map_rel, fun _ _ => rfl, ?_⟩
    intro d ss s D x
    obtain ⟨D, rfl⟩ := PlanarArc.orientedEquiv.surjective D
    choose x' hx using fun i => Quot.exists_rep (x i)
    obtain rfl : (fun i => Quot.mk _ (x' i)) = x := funext hx
    refine (congrArg (Quot.map (Φ _ _) h.map_rel) (hA D x')).trans ?_
    exact (Quot.sound (h.map_op D x')).trans (hB D _).symm
  · rintro ⟨hr, hr', Ψ, hΨ, hm⟩
    have h₁ : ∀ {d : ℕ} (k : Fin d → ℕ) (s : ∀ i, Fin (k i) → Bool) (l : ℕ) (t : Fin l → Bool)
        (D : Canon.OrientedPlanarArcDiagram s t) (x y : ∀ i, P (k i) (s i)),
        (∀ i, r (k i) (s i) (x i) (y i)) → r l t (op D x) (op D y) :=
      fun {d} => forall_strings fun ss => forall_string fun s D x y hxy => by
        rw [← mk_eq_mk_iff (hr _ _), ← hA, ← hA]
        exact congrArg _ (funext fun i => Quot.sound (hxy i))
    have h₂ : ∀ {d : ℕ} (k : Fin d → ℕ) (s : ∀ i, Fin (k i) → Bool) (l : ℕ) (t : Fin l → Bool)
        (D : Canon.OrientedPlanarArcDiagram s t) (x y : ∀ i, Q (k i) (s i)),
        (∀ i, r' (k i) (s i) (x i) (y i)) → r' l t (op' D x) (op' D y) :=
      fun {d} => forall_strings fun ss => forall_string fun s D x y hxy => by
        rw [← mk_eq_mk_iff (hr' _ _), ← hB, ← hB]
        exact congrArg _ (funext fun i => Quot.sound (hxy i))
    have h₃ : ∀ (n : ℕ) (s : Fin n → Bool) (x y : P n s), r n s x y → r' n s (Φ n s x) (Φ n s y) :=
      forall_string fun s x y hxy => by
        rw [← mk_eq_mk_iff (hr' _ _), ← hΨ, ← hΨ]
        exact congrArg _ (Quot.sound hxy)
    have h₄ : ∀ {d : ℕ} (k : Fin d → ℕ) (s : ∀ i, Fin (k i) → Bool) (l : ℕ) (t : Fin l → Bool)
        (D : Canon.OrientedPlanarArcDiagram s t) (x : ∀ i, P (k i) (s i)),
        r' l t (Φ l t (op D x)) (op' D fun i => Φ (k i) (s i) (x i)) :=
      fun {d} => forall_strings fun ss => forall_string fun s D x => by
        rw [← mk_eq_mk_iff (hr' _ _), ← hΨ, ← hA, hm, ← hB]
        exact congrArg _ (funext fun i => hΨ _ _)
    exact ⟨hr, hr', h₁ _ _ _ _, h₂ _ _ _ _, h₃ _ _, h₄ _ _ _ _⟩

end PlanarAlgebra

end Published3.Links
