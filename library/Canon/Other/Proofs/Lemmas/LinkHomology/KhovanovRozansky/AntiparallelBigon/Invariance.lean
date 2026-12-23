import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Finiteness
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Smoothing
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Splitting
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CubeStates
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InvarianceReduction
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkingIndependence

/-!
# The second move for opposite strands

The cube of a bigon of opposite strands is a square with the resolutions in normal variables at
its corners, so their splitting makes its complex that of two arcs, with any markings.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon

open MatrixFactorization
open Canon.Lemmas.LinkHomology (StateDecomposition)

variable (ρ : Bool) (n : ℕ)

/-- A resolution in normal variables as an object of `hmf_w`. -/
abbrev stateClass (s : Finset (Fin 2)) : HMF n (boundaryPotential n (inward ρ)) :=
  ⟨⟨state ρ n s⟩, state_hasFiniteCohomology ρ n s⟩

/-- A resolution of the code is that resolution in normal variables, in `hmf_w`. -/
def stateClassIso (s : Finset (Fin 2)) :
    (marking ρ).stateObj n (isInward_bigon ρ) s ≅ stateClass ρ n s :=
  (finiteCohomology n (boundaryPotential n (inward ρ))).isoMk
    ((CategoryTheory.Quotient.functor _).mapIso (stateIso ρ n s (isInward_bigon ρ)))

/-- The complex of the marked code decomposed into resolutions in normal variables. -/
def bigonStates : StateDecomposition (S := Finset (Fin 2))
    ((marking ρ).cubeComplex n (isInward_bigon ρ))
    (fun s => Marking.height (bigon ρ) s) (stateClass ρ n) :=
  let P := (marking ρ).cubeStates n (isInward_bigon ρ)
  { incl := fun s l h => (stateClassIso ρ n s).inv ≫ P.incl s l h
    proj := fun s l h => P.proj s l h ≫ (stateClassIso ρ n s).hom
    incl_proj_self := fun s l h => by
      rw [Category.assoc, reassoc_of% (P.incl_proj_self s l h), Iso.inv_hom_id]
    incl_proj_ne := fun s t l h h' hst => by
      rw [Category.assoc, reassoc_of% (P.incl_proj_ne s t l h h' hst), zero_comp, comp_zero]
    total := fun l => (Finset.sum_congr rfl fun s _ => by
      rw [Category.assoc, Iso.hom_inv_id_assoc]).trans (P.total l) }

/-- An entry between neighbours is the edge map with its sign. -/
lemma bigonStates_entry (t : Finset (Fin 2)) (c : Fin 2) (hc : Marking.EndsAt (bigon ρ) t c)
    (l : ℤ) (h : Marking.height (bigon ρ) (symmDiff t {c}) = l)
    (h' : Marking.height (bigon ρ) t = l + 1) :
    (bigonStates ρ n).entry (symmDiff t {c}) t l h h' =
      Marking.edgeSign (bigon ρ) t c • HMF.mapOfHom (state_hasFiniteCohomology ρ n _)
        (state_hasFiniteCohomology ρ n t) (stateEdge ρ n t (isInward_bigon ρ) c hc) := by
  let P := (marking ρ).cubeStates n (isInward_bigon ρ)
  refine (?_ : _ = (stateClassIso ρ n (symmDiff t {c})).inv ≫ P.entry _ t l h h' ≫
    (stateClassIso ρ n t).hom).trans ?_
  · simp [StateDecomposition.entry, bigonStates, P]
  · refine (congrArg (fun g => (stateClassIso ρ n (symmDiff t {c})).inv ≫ g ≫
      (stateClassIso ρ n t).hom)
        ((marking ρ).cubeStates_entry_edge n (isInward_bigon ρ) t c hc l h h')).trans ?_
    refine ((congrArg ((stateClassIso ρ n (symmDiff t {c})).inv ≫ ·)
      (Preadditive.zsmul_comp _ _ _)).trans (Preadditive.comp_zsmul _ _ _)).trans ?_
    refine congrArg (Marking.edgeSign (bigon ρ) t c • ·) ?_
    apply ObjectProperty.hom_ext
    rfl

/-- The heights of the four resolutions. -/
lemma height_bigon (s : Finset (Fin 2)) :
    Marking.height (bigon ρ) s =
      (if (0 : Fin 2) ∈ s then (-1 : ℤ) else 0) + if (1 : Fin 2) ∈ s then 1 else 0 := by
  show (∑ c ∈ s, if (![true, false] c : Bool) then (-1 : ℤ) else 1) = _
  revert s; decide

/-- For `n ≥ 2` the complexes of the normal forms and of two arcs pulled apart agree, for all
markings. -/
theorem isShiftedComplex_bigon (k : ℕ) :
    IsShiftedComplex (k + 2) (bigon ρ) (VirtualTangleDiagram.arcsPair ρ (!ρ)) := by
  intro ε hε
  obtain rfl : inward ρ = ε := (isInward_bigon ρ).symm.trans hε
  refine ⟨isInward_arcsPair ρ, fun μ μ' => ?_⟩
  let P := bigonStates ρ (k + 2)
  let K := (marking ρ).cubeComplex (k + 2) (isInward_bigon ρ)
  let L := (pairMarking ρ).cubeComplex (k + 2) (isInward_arcsPair ρ)
  let eL : L.X 0 ≅ (⟨⟨arcs ρ (k + 2) true⟩, arcs_hasFiniteCohomology ρ (k + 2) true⟩ :
      HMF (k + 2) (boundaryPotential (k + 2) (inward ρ))) :=
    (finiteCohomology (k + 2) (boundaryPotential (k + 2) (inward ρ))).isoMk
      ((CategoryTheory.Quotient.functor _).mapIso (pairIso ρ (k + 2) (isInward_arcsPair ρ)))
  have hh := height_bigon ρ
  have h₀ : Marking.height (bigon ρ) (∅ : Finset (Fin 2)) = 0 := by rw [hh]; decide
  have hW : Marking.height (bigon ρ) (Finset.univ : Finset (Fin 2)) = 0 := by rw [hh]; decide
  have hX : Marking.height (bigon ρ) ({0} : Finset (Fin 2)) = -1 := by rw [hh]; decide
  have hY : Marking.height (bigon ρ) ({1} : Finset (Fin 2)) = 1 := by rw [hh]; decide
  have only : ∀ (s : Finset (Fin 2)) (l : ℤ), Marking.height (bigon ρ) s = l →
      (s = ∅ ∧ l = 0) ∨ (s = Finset.univ ∧ l = 0) ∨ (s = ({0} : Finset (Fin 2)) ∧ l = -1) ∨
        (s = ({1} : Finset (Fin 2)) ∧ l = 1) := by
    intro s l h
    subst h
    rw [hh]
    revert s
    decide
  have single : ∀ (s : Finset (Fin 2)) (l : ℤ) (h : Marking.height (bigon ρ) s = l), l ≠ 0 →
      P.proj s l h ≫ P.incl s l h = 𝟙 (K.X l) := fun s l h hl => P.hom_ext' fun t ht => by
    obtain rfl : s = t := by
      rcases only s l h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;>
        rcases only t l ht with ⟨-, e'⟩ | ⟨-, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ <;>
        first | rfl | omega
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.incl s l h)
      (P.incl_proj_self s l ht)).trans ((Category.id_comp _).trans (Category.comp_id _).symm))
  let eX : K.X (-1) ≅ stateClass ρ (k + 2) {0} :=
    ⟨P.proj ({0} : Finset (Fin 2)) (-1) hX, P.incl ({0} : Finset (Fin 2)) (-1) hX,
      single _ _ hX (by decide), P.incl_proj_self _ _ hX⟩
  let eY : K.X 1 ≅ stateClass ρ (k + 2) {1} :=
    ⟨P.proj ({1} : Finset (Fin 2)) 1 hY, P.incl ({1} : Finset (Fin 2)) 1 hY,
      single _ _ hY (by decide), P.incl_proj_self _ _ hY⟩
  have entry : ∀ (t s : Finset (Fin 2)) (c : Fin 2), s = symmDiff t {c} →
      (c ∈ t ↔ c = 1) → ∀ (l m : ℤ), m = l + 1 → ∀ (h : Marking.height (bigon ρ) s = l)
      (h' : Marking.height (bigon ρ) t = m) (σ : ℤ),
      (-1) ^ (t.filter fun a => c < a).card = σ →
      ∃ f : state ρ (k + 2) s ⟶ state ρ (k + 2) t, (∀ v, f.1 v = edge ρ (k + 2) t c v) ∧
        P.incl s l h ≫ K.d l m ≫ P.proj t m h' =
          σ • HMF.mapOfHom (state_hasFiniteCohomology ρ (k + 2) s)
            (state_hasFiniteCohomology ρ (k + 2) t)
            f := by
    rintro t s c rfl hc l m rfl h h' σ rfl
    have hc' : Marking.EndsAt (bigon ρ) t c := hc.trans
      ((by decide : ∀ a : Fin 2, a = 1 ↔ ![true, false] a = false) c)
    refine ⟨stateEdge ρ (k + 2) t (isInward_bigon ρ) c hc',
      stateEdge_apply ρ (k + 2) t (isInward_bigon ρ) c hc', ?_⟩
    refine (bigonStates_entry ρ (k + 2) t c hc' l h h').trans (congrArg (· • _) ?_)
    simp [Marking.edgeSign]
    rfl
  obtain ⟨fXA, hXA, eqXA⟩ := entry ∅ {0} 0 (by decide) (by decide) (-1) 0 rfl hX h₀ 1 (by decide)
  obtain ⟨fAY, hAY, eqAY⟩ := entry {1} ∅ 1 (by decide) (by decide) 0 1 rfl h₀ hY 1 (by decide)
  obtain ⟨fWY, hWY, eqWY⟩ :=
    entry {1} Finset.univ 0 (by decide) (by decide) 0 1 rfl hW hY (-1) (by decide)
  rw [one_zsmul] at eqXA eqAY
  rw [neg_one_zsmul] at eqWY
  obtain ⟨e⟩ := nonempty_homotopyEquiv_arcs ρ (l := k) (K := K) (L := L)
    (fun i h₁ h₂ h₃ => Marking.isZero_chainsObj _ _ ⟨fun x => by
      rcases only x.1.1 i x.1.2 with ⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r⟩ <;> contradiction⟩)
    (fun i hi => isZero_pairMarking ρ (k + 2) _ hi) (state_hasFiniteCohomology ρ (k + 2))
    fXA hXA fAY hAY fWY hWY eX eY
    (P.incl (∅ : Finset (Fin 2)) 0 h₀) (P.proj (∅ : Finset (Fin 2)) 0 h₀)
    (-P.incl (Finset.univ : Finset (Fin 2)) 0 hW) (-P.proj (Finset.univ : Finset (Fin 2)) 0 hW)
    (P.incl_proj_self _ _ _)
    (by rw [Preadditive.neg_comp_neg, P.incl_proj_self])
    (by rw [Preadditive.comp_neg, P.incl_proj_ne _ _ _ _ _ (by decide), neg_zero])
    (by rw [Preadditive.neg_comp, P.incl_proj_ne _ _ _ _ _ (by decide), neg_zero])
    (P.hom_ext' fun s hs => by
      rcases only s 0 hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, r⟩ | ⟨-, r⟩
      · simp [reassoc_of% (P.incl_proj_self (∅ : Finset (Fin 2)) 0 h₀),
          reassoc_of% (P.incl_proj_ne (∅ : Finset (Fin 2)) Finset.univ 0 h₀ hW (by decide))]
        exact (Category.comp_id _).symm
      · simp [reassoc_of% (P.incl_proj_self (Finset.univ : Finset (Fin 2)) 0 hW),
          reassoc_of% (P.incl_proj_ne (Finset.univ : Finset (Fin 2)) ∅ 0 hW h₀ (by decide))]
        exact (Category.comp_id _).symm
      · exact absurd r (by decide)
      · exact absurd r (by decide))
    eqXA eqAY (by rw [Preadditive.neg_comp]; exact (congrArg Neg.neg eqWY).trans (neg_neg _))
    (arcs_hasFiniteCohomology ρ (k + 2) true) eL
  obtain ⟨a⟩ := Marking.nonempty_tangleComplex_iso_marking (k + 2) hε μ (marking ρ)
  obtain ⟨b⟩ := Marking.nonempty_tangleComplex_iso_marking (k + 2) (isInward_arcsPair ρ)
    (pairMarking ρ) μ'
  have hk : (0 : ZMod 2) =
      (bigon ρ).numCrossings + (VirtualTangleDiagram.arcsPair ρ (!ρ)).numCrossings := by
    show (0 : ZMod 2) = ((2 : ℕ) : ZMod 2) + ((0 : ℕ) : ZMod 2)
    decide
  exact ⟨a ≪≫ HomotopyCategory.isoOfHomotopyEquiv e ≪≫ b ≪≫
    (shiftComplexesZero (k + 2) _ _ _).symm ≪≫ shiftComplexesCongr (k + 2) _ _ hk rfl _⟩

end Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon
