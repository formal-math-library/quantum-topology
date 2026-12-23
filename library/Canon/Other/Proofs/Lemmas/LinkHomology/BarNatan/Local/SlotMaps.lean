import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Transport
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Admissible
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Coherence

/-!
# Maps in one piece of a cut

A map in one piece, with identities at the pieces that do not change, gives a map of cut diagrams.
Such maps compose in the piece, and generators of one degree give one
map up to homotopy and sign. In a refined cut a map in an inner piece is a map in the piece that
holds it.

## Main definitions

* `Canon.BarNatan.slotFamily`: a map at one piece and identities at the others.

## Main results

* `Canon.BarNatan.Cut.map_slot_comp`;
* `Canon.BarNatan.Cut.toKobUpToSign_map_slot_eq`;
* `Canon.BarNatan.Cut.IsRefinement.toKobUpToSign_map_slot`.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory

section Family

variable {R : Type} [CommRing R] {d : ℕ} {k : Fin d → ℕ}
  {T T' T'' : ∀ i, VirtualTangleDiagram (k i)} {hT : ∀ i, (T i).IsPlanar}
  {hT' : ∀ i, (T' i).IsPlanar} {hT'' : ∀ i, (T'' i).IsPlanar}

variable (T T') in
/-- A piece that does not change has the identity. -/
def sameMap (hT : ∀ i, (T i).IsPlanar) (hT' : ∀ i, (T' i).IsPlanar) (i : Fin d) :
    (T i).bracket R (hT i) ⟶ (T' i).bracket R (hT' i) :=
  haveI := Classical.propDecidable (T i = T' i)
  if h : T i = T' i then eqToHom (by simp only [h]) else 0

theorem sameMap_self (i : Fin d) : sameMap T T hT hT i = 𝟙 ((T i).bracket R (hT i)) := by
  simp [sameMap]

theorem sameMap_comp {i : Fin d} (h : T i = T' i) (h' : T' i = T'' i) :
    (sameMap T T' hT hT' i : (T i).bracket R (hT i) ⟶ _) ≫ sameMap T' T'' hT' hT'' i =
      sameMap T T'' hT hT'' i := by
  rw [sameMap, dif_pos h, sameMap, dif_pos h', sameMap, dif_pos (h.trans h'), eqToHom_trans]

theorem sameMap_homogeneous (i : Fin d) :
    IsHomogeneousMap 0 (sameMap T T' hT hT' i : (T i).bracket R (hT i) ⟶ _) := by
  unfold sameMap
  split
  · exact isHomogeneousMap_eqToHom _
  · exact fun r x y => Submodule.zero_mem _

/-- A map at one piece and identities at the others. -/
def slotFamily (i₀ : Fin d) (f : (T i₀).bracket R (hT i₀) ⟶ (T' i₀).bracket R (hT' i₀)) :
    ∀ i, (T i).bracket R (hT i) ⟶ (T' i).bracket R (hT' i) :=
  Function.update (sameMap T T' hT hT') i₀ f

theorem slotFamily_self (i₀ : Fin d) (f : (T i₀).bracket R (hT i₀) ⟶ (T' i₀).bracket R (hT' i₀)) :
    slotFamily i₀ f i₀ = f :=
  Function.update_self ..

theorem slotFamily_of_ne {i₀ i : Fin d} (h : i ≠ i₀)
    (f : (T i₀).bracket R (hT i₀) ⟶ (T' i₀).bracket R (hT' i₀)) :
    slotFamily i₀ f i = sameMap T T' hT hT' i :=
  Function.update_of_ne h ..

theorem slotFamily_id (i₀ : Fin d) :
    slotFamily i₀ (𝟙 ((T i₀).bracket R (hT i₀))) = fun i => 𝟙 ((T i).bracket R (hT i)) := by
  funext i
  rcases eq_or_ne i i₀ with rfl | h
  · exact slotFamily_self _ _
  · rw [slotFamily_of_ne h, sameMap_self]

theorem slotFamily_comp {i₀ : Fin d} (h : ∀ i, i ≠ i₀ → T i = T' i)
    (h' : ∀ i, i ≠ i₀ → T' i = T'' i)
    (f : (T i₀).bracket R (hT i₀) ⟶ (T' i₀).bracket R (hT' i₀))
    (g : (T' i₀).bracket R (hT' i₀) ⟶ (T'' i₀).bracket R (hT'' i₀)) (i : Fin d) :
    slotFamily i₀ f i ≫ slotFamily i₀ g i = slotFamily i₀ (f ≫ g) i := by
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [slotFamily_self, slotFamily_self, slotFamily_self]
  · rw [slotFamily_of_ne hi, slotFamily_of_ne hi, slotFamily_of_ne hi,
      sameMap_comp (h i hi) (h' i hi)]

end Family

namespace Cut

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l} {R : Type} [CommRing R]
  {T T' T'' : ∀ i, VirtualTangleDiagram (k i)} {D D' D'' : VirtualTangleDiagram l}
  {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar} {hT'' : ∀ i, (T'' i).IsPlanar}
  (c : Cut A T D) (c' : Cut A T' D') (c'' : Cut A T'' D'') (hD : D.IsPlanar) (hD' : D'.IsPlanar)
  (hD'' : D''.IsPlanar)

/-- Maps in one piece compose in the piece. -/
theorem map_slot_comp {i₀ : Fin d} (h : ∀ i, i ≠ i₀ → T i = T' i)
    (h' : ∀ i, i ≠ i₀ → T' i = T'' i)
    (f : (T i₀).bracket R (hT i₀) ⟶ (T' i₀).bracket R (hT' i₀))
    (g : (T' i₀).bracket R (hT' i₀) ⟶ (T'' i₀).bracket R (hT'' i₀)) :
    c.map c' hD hD' (slotFamily i₀ f) ≫ c'.map c'' hD' hD'' (slotFamily i₀ g) =
      c.map c'' hD hD'' (slotFamily i₀ (f ≫ g)) :=
  (c.map_comp c' c'' hD hD' hD'' _ _).trans
    (congrArg _ (funext fun i => slotFamily_comp h h' f g i))

/-- A homotopy equivalence in one piece gives maps that are inverse up to homotopy. -/
theorem nonempty_homotopy_map_slot_inv {i₀ : Fin d} (h : ∀ i, i ≠ i₀ → T i = T' i)
    (E : HomotopyEquiv ((T i₀).bracket R (hT i₀)) ((T' i₀).bracket R (hT' i₀))) :
    Nonempty (Homotopy (c'.map c hD' hD (slotFamily i₀ E.inv) ≫
      c.map c' hD hD' (slotFamily i₀ E.hom)) (𝟙 _)) := by
  rw [c'.map_slot_comp c c' hD' hD hD' (fun i hi => (h i hi).symm) h, ← c'.map_id hD',
    ← slotFamily_id i₀]
  refine c'.nonempty_homotopy_map c' hD' hD' fun i => ?_
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [slotFamily_self, slotFamily_self]
    exact ⟨E.homotopyInvHomId⟩
  · rw [slotFamily_of_ne hi, slotFamily_of_ne hi]
    exact ⟨Homotopy.refl _⟩

/-- The degree of a map in one piece is its degree there. -/
theorem isHomogeneousMap_map_slot {i₀ : Fin d} {e : ℤ}
    {f : (T i₀).bracket R (hT i₀) ⟶ (T' i₀).bracket R (hT' i₀)} (hf : IsHomogeneousMap e f) :
    IsHomogeneousMap e (c.map c' hD hD' (slotFamily i₀ f)) := by
  classical
  have := c.isHomogeneousMap_map c' hD hD' (fun i => if i = i₀ then e else 0)
    (f := slotFamily i₀ f) fun i => by
      rcases eq_or_ne i i₀ with rfl | hi
      · rwa [slotFamily_self, if_pos rfl]
      · rw [slotFamily_of_ne hi, if_neg hi]
        exact sameMap_homogeneous i
  simpa using this

/-- Identities in all pieces, between equal pieces cut in the same way, give the identity. -/
theorem map_sameMap_heq (hTT : T = T') (hDD : D = D') (hc : HEq c c') :
    c.map c' hD hD' (sameMap T T' hT hT') =
      eqToHom (show D.bracket R hD = D'.bracket R hD' by simp only [hDD]) := by
  subst hTT hDD
  obtain rfl := eq_of_heq hc
  rw [show (sameMap T T hT hT' : ∀ i, (T i).bracket R (hT i) ⟶ _) =
    fun i => 𝟙 ((T i).bracket R (hT i)) from funext fun i => sameMap_self i, map_id]
  rfl

end Cut

namespace Cut

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : VirtualTangleDiagram 0}

/-- Generators of one degree in a piece give one map up to homotopy and sign. -/
theorem toKobUpToSign_map_slot_eq {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
    (c : Cut A T D) (c' : Cut A T' D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) {i₀ : Fin d} {e : ℤ}
    {f g : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀)}
    (hf : IsDegreeGenerator e f) (hg : IsDegreeGenerator e g) :
    (toKobUpToSign ℤ).map (c.map c' hD hD' (slotFamily i₀ f)) =
      (toKobUpToSign ℤ).map (c.map c' hD hD' (slotFamily i₀ g)) := by
  refine c.toKobUpToSign_map_congr c' hD hD' fun i => ?_
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [slotFamily_self, slotFamily_self]
    exact hf.homotopic_or_homotopic_neg hg
  · rw [slotFamily_of_ne hi, slotFamily_of_ne hi]
    exact .inl ⟨Homotopy.refl _⟩

variable {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ} {E : ∀ i, ArcCode (k' i) (k i)}
  {S S' : ∀ i j, VirtualTangleDiagram (k' i j)} {hS : ∀ i j, (S i j).IsPlanar}
  {hS' : ∀ i j, (S' i j).IsPlanar}
  {cA : Cut A T D} {cA' : Cut A T' D'} {cE : ∀ i, Cut (E i) (S i) (T i)}
  {cE' : ∀ i, Cut (E i) (S' i) (T' i)} {cC : Cut (A.comp E) (flatPieces S) D}
  {cC' : Cut (A.comp E) (flatPieces S') D'}

/-- Maps in the inner pieces of one piece are a map in that piece. -/
theorem IsRefinement.toKobUpToSign_map_slot (h : IsRefinement cA cE cC)
    (h' : IsRefinement cA' cE' cC') (hT : ∀ i, (T i).IsPlanar) (hT' : ∀ i, (T' i).IsPlanar)
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) {i₀ : Fin d}
    (hsameT : ∀ i, i ≠ i₀ → T i = T' i) (hsameS : ∀ i, i ≠ i₀ → S i = S' i)
    (hsame : ∀ i, i ≠ i₀ → HEq (cE i) (cE' i))
    (f : ∀ i j, (S i j).bracket ℤ (hS i j) ⟶ (S' i j).bracket ℤ (hS' i j))
    (hf : ∀ i, i ≠ i₀ → f i = sameMap (S i) (S' i) (hS i) (hS' i)) :
    (toKobUpToSign ℤ).map (cC.map cC' hD hD'
        fun p => f (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) =
      (toKobUpToSign ℤ).map (cA.map cA' hD hD'
        (slotFamily i₀ ((cE i₀).map (cE' i₀) (hT i₀) (hT' i₀) (f i₀)))) := by
  refine ((h.map_eq_or_eq_neg h' hT hT' hD hD' f).elim
    (fun e => toKobUpToSign_map_eq (.inl ⟨Homotopy.ofEq e⟩))
    (fun e => toKobUpToSign_map_eq (.inr ⟨Homotopy.ofEq e⟩))).trans ?_
  refine congrArg (toKobUpToSign ℤ).map (congrArg _ (funext fun i => ?_))
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [slotFamily_self]
  · rw [slotFamily_of_ne hi, hf i hi,
      map_sameMap_heq (hTT := hsameS i hi) (hDD := hsameT i hi) (hc := hsame i hi), sameMap,
      dif_pos (hsameT i hi)]

end Cut

end Canon.BarNatan

end
