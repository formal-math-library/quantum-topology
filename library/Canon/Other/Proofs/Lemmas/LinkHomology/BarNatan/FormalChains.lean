import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BracketListing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LinkBracket
import Canon.Other.Proofs.Lemmas.LinkHomology.Rationalisation
import Canon.Other.Proofs.LinkHomology.BarNatan.CobordismMaps
import Canon.Other.Proofs.LinkHomology.BarNatan.KhovanovTQFT

/-!
# Formal chain maps read on Khovanov chains

Khovanov's TQFT turns each entry of a matrix of formal cobordisms between two brackets into a
matrix on labellings. With the sign `-1` to the number of pairs of `1`-smoothed crossings at both
ends, which turns the signs of the formal edges into those of the Khovanov differential, this gives
a linear map of Khovanov chains over any ring, compatible with composition.

## Main definitions

* `Canon.LinkHomology.entryValue`: the value of one entry;
* `Canon.LinkHomology.familyChains`: the map of chains of a family of formal matrices;
* `Canon.LinkHomology.formalChains`: that of a chain map of formal brackets.
-/

noncomputable section

open CategoryTheory

namespace Canon

namespace LinkHomology

open BarNatan UnorientedVirtualTangleDiagram

variable {D D' D'' : LinkDiagram}
  {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
  {hD'' : (VirtualTangleDiagram.ofLinkDiagram D'').IsPlanar}

/-- A renaming cylinder has the coefficient one between labellings that correspond. -/
theorem cobordismCoeff_relabel {k : Type*} [CommRing k] {S T : Smoothing 0}
    (ε : S.Circle ≃ T.Circle) (hm : T.matching = S.matching) (x : S.Circle → KhovanovLabel)
    (y : T.Circle → KhovanovLabel) :
    cobordismCoeff k (Cobordism.relabel ε hm) x y = if y = x ∘ ε.symm then 1 else 0 := by
  have h : cobordismCoeff k (Cobordism.relabel ε hm) x y =
      cobordismCoeff k (Cobordism.id S) x (y ∘ ε) := by
    rw [cobordismCoeff, cobordismCoeff, Cobordism.relabel_components, Cobordism.id_components,
      stateValue_map]
    · refine stateValue_congr fun p _ a _ => ?_
      rcases a with c | c | i
      exacts [rfl, rfl, i.elim0]
    · exact Function.injective_id.sumMap (ε.injective.sumMap Function.injective_id)
  rw [h, cobordismCoeff_id]
  exact if_congr ⟨fun e => funext fun c => by simp [e], fun e => funext fun c =>
      by simp [e]⟩ rfl rfl

/-- A renaming cylinder takes a combination of labellings to the renamed one. -/
theorem cobordismMap_relabel {k : Type*} [CommRing k] {S T : Smoothing 0}
    (ε : S.Circle ≃ T.Circle) (hm : T.matching = S.matching) (w : (S.Circle → KhovanovLabel) → k)
    (y : T.Circle → KhovanovLabel) :
    cobordismMap k (Cobordism.relabel ε hm) w y = w (y ∘ ε) := by
  simp only [cobordismMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    cobordismCoeff_relabel]
  rw [Finset.sum_eq_single (y ∘ ε)]
  · rw [if_pos (funext fun c => by simp), one_mul]
  · intro x _ hx
    rw [if_neg (fun e => hx (funext fun c => by simp [e])), zero_mul]
  · exact fun e => absurd (Finset.mem_univ _) e

/-- Labels of the circles of a state of a diagram, read on the circles of its code. -/
def codeLabels (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (B : Finset (Fin D.numCrossings)) :
    (D.Circle B → KhovanovLabel) ≃ ((stateSmoothing hD B).Circle → KhovanovLabel) :=
  Equiv.arrowCongr (closedCircleEquiv hD B) (Equiv.refl _)

section Entry

variable {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
  {B'' : Finset (Fin D''.numCrossings)}

/-- The coefficient from the labelling `x` to the labelling `y` in Khovanov's TQFT of a morphism
between the smoothings at two states. -/
def entryValue (e : StateHom ℤ hD hD' B B') (x : D.Circle B → KhovanovLabel)
    (y : D'.Circle B' → KhovanovLabel) : ℤ :=
  dottedHomMap ℤ _ _ (localToDotted _ _ e.1) (Pi.single (codeLabels hD B x) 1)
    (codeLabels hD' B' y)

@[simp] theorem entryValue_zero (x : D.Circle B → KhovanovLabel)
    (y : D'.Circle B' → KhovanovLabel) : entryValue (0 : StateHom ℤ hD hD' B B') x y = 0 := by
  show dottedHomMap ℤ _ _ (localToDotted _ _ 0) _ _ = 0
  simp

theorem entryValue_add (e f : StateHom ℤ hD hD' B B') (x : D.Circle B → KhovanovLabel)
    (y : D'.Circle B' → KhovanovLabel) :
    entryValue (e + f) x y = entryValue e x y + entryValue f x y := by
  show dottedHomMap ℤ _ _ (localToDotted _ _ (e.1 + f.1)) _ _ = _
  simp [entryValue]

theorem entryValue_smul (c : ℤ) (e : StateHom ℤ hD hD' B B') (x : D.Circle B → KhovanovLabel)
    (y : D'.Circle B' → KhovanovLabel) : entryValue (c • e) x y = c * entryValue e x y := by
  show dottedHomMap ℤ _ _ (localToDotted _ _ (c • e.1)) _ _ = _
  simp [entryValue]

theorem entryValue_sum {ι : Type*} (s : Finset ι) (e : ι → StateHom ℤ hD hD' B B')
    (x : D.Circle B → KhovanovLabel) (y : D'.Circle B' → KhovanovLabel) :
    entryValue (∑ i ∈ s, e i) x y = ∑ i ∈ s, entryValue (e i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, entryValue_add, ih]

/-- The value of a composite is the product of the values. -/
theorem entryValue_comp (e : StateHom ℤ hD hD' B B') (f : StateHom ℤ hD' hD'' B' B'')
    (x : D.Circle B → KhovanovLabel) (z : D''.Circle B'' → KhovanovLabel) :
    entryValue (e ≫ f) x z = ∑ y, entryValue e x y * entryValue f y z := by
  show dottedHomMap ℤ _ _ (localToDotted _ _ (localComp e.1 f.1)) _ _ = _
  rw [localToDotted_comp, dottedHomMap_comp, LinearMap.comp_apply]
  conv_lhs => rw [← (Pi.basisFun ℤ _).sum_repr (dottedHomMap ℤ _ _ (localToDotted _ _ e.1)
    (Pi.single (codeLabels hD B x) 1))]
  rw [map_sum, Finset.sum_apply, ← (codeLabels hD' B').sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, Pi.smul_apply, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul]
  rfl

/-- The value of a cobordism is its coefficient. -/
theorem entryValue_ofCobordism
    (f : Cobordism (stateSmoothing hD B) (stateSmoothing hD' B')) (hf : f.IsUndotted)
    (x : D.Circle B → KhovanovLabel) (y : D'.Circle B' → KhovanovLabel) :
    entryValue (UndottedCob.ofCobordism f hf : StateHom ℤ hD hD' B B') x y =
      cobordismCoeff ℤ f (codeLabels hD B x) (codeLabels hD' B' y) := by
  show dottedHomMap ℤ _ _ (localToDotted _ _ (localClass _ f)) _ _ = _
  simp [localToDotted_localClass, cobordismMap]

end Entry

theorem entryValue_id {B : Finset (Fin D.numCrossings)} (x y : D.Circle B → KhovanovLabel) :
    entryValue (hD := hD) (hD' := hD) (𝟙 _) x y = if x = y then 1 else 0 := by
  refine (entryValue_ofCobordism (Cobordism.id _) (Cobordism.isUndotted_id _) x y).trans ?_
  simp [cobordismCoeff_id, (codeLabels hD B).injective.eq_iff]

/-- A formal edge of the cube takes the coefficient of the Khovanov differential, up to the sign
of the height. -/
theorem entryValue_edgeEntry (hP : D.IsPlanar) (B B' : Finset (Fin D.numCrossings))
    (x : D.Circle B → KhovanovLabel) (y : D.Circle B' → KhovanovLabel) :
    entryValue (hD := hD) (hD' := hD) (edgeEntry ℤ hD B B') x y =
      (-1) ^ B.card * KhovanovGenerator.differentialCoeff (0 : ℤ) 0
        (⟨B, x⟩ : KhovanovGenerator D.toUnorientedDiagram) ⟨B', y⟩ := by
  rw [← hP.dottedHomMap_formalDifferentialEntry (k := ℤ)]
  have h := closedStateIso_comp_edgeEntry ℤ hD B B'
  have hiso : ∀ (A : Finset (Fin D.numCrossings)) (w : (D.Circle A → KhovanovLabel) → ℤ)
      (u : (stateSmoothing hD A).Circle → KhovanovLabel),
      dottedHomMap ℤ _ _ (closedStateIso ℤ hD A).hom w u = w (u ∘ closedCircleEquiv hD A) :=
    fun A w u => by
      show dottedHomMap ℤ _ _ (localToDotted (D.stateSmoothing A) _ (localClass _
        (Cobordism.relabel (closedCircleEquiv hD A) (stateSmoothing_matching_closed hD A)))) w u = _
      rw [localToDotted_localClass, dottedHomMap_localClass]
      exact cobordismMap_relabel (S := D.stateSmoothing A) _ _ w u
  have hmap : ∀ (A : Finset (Fin D.numCrossings)) (l : D.Circle A → KhovanovLabel),
      dottedHomMap ℤ _ _ (closedStateIso ℤ hD A).hom (Pi.single l 1) =
        Pi.single (codeLabels hD A l) 1 := fun A l => funext fun u => by
    refine (hiso A _ u).trans ?_
    show (Pi.single l 1 : _ → ℤ) ((codeLabels hD A).symm u) = _
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (Equiv.symm_apply_eq _) rfl rfl
  have hy : ∀ w, dottedHomMap ℤ _ _ (closedStateIso ℤ hD B').hom w (codeLabels hD B' y) = w y :=
    fun w => (hiso B' w _).trans (congrArg w ((codeLabels hD B').symm_apply_apply y))
  refine Eq.trans ?_ (hy _)
  show dottedHomMap ℤ _ _ (localToDotted _ _ (edgeEntry ℤ hD B B').1) _ _ = _
  rw [← hmap]
  exact congr($(((dottedHomMap_comp ℤ _ _).symm.trans
    (congrArg (dottedHomMap ℤ _ _) h)).trans (dottedHomMap_comp ℤ _ _)) (Pi.single x 1)
      (codeLabels hD B' y))

variable (R : Type*) [CommRing R]

/-- The signs at the middle of a composite cancel. -/
theorem mul_neg_one_pow_cancel (a b c : ℕ) (u w : ℤ) :
    (-1) ^ (a + b) * u * ((-1) ^ (b + c) * w) = (-1 : ℤ) ^ (a + c) * (u * w) := by
  have h : ((-1 : ℤ) ^ b) * (-1) ^ b = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [pow_add]
  linear_combination ((-1 : ℤ) ^ a * (-1) ^ c * u * w) * h

/-- A family of matrices of formal cobordisms between the degrees of two brackets. -/
abbrev FormalFamily (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) :=
  ∀ r r', ((VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD).X r ⟶
    ((VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD').X r'

/-- The coefficient between two generators of a family of matrices of formal cobordisms. -/
def familyCoeff (f : FormalFamily hD hD') (g : KhovanovGenerator D.toUnorientedDiagram)
    (g' : KhovanovGenerator D'.toUnorientedDiagram) : ℤ :=
  (-1) ^ (g.state.card.choose 2 + g'.state.card.choose 2) *
    entryValue (hD := hD) (hD' := hD')
      (f g.homologicalDegree g'.homologicalDegree ⟨g.state, rfl⟩ ⟨g'.state, rfl⟩) g.label g'.label

/-- The family of a chain map of formal brackets. -/
def chainFamily (φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
    (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD') : FormalFamily hD hD' :=
  fun r r' => if h : r = r' then φ.f r ≫ eqToHom (by rw [h]) else 0

/-- The map of Khovanov chains of a family of matrices of formal cobordisms. -/
def familyChains (f : FormalFamily hD hD') :
    (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  Matrix.mulVecLin (Matrix.of fun g' g => (familyCoeff f g g' : R))

theorem familyCoeff_layer (f : FormalFamily hD hD') {r r' : ℤ}
    (B : (VirtualTangleDiagram.ofLinkDiagram D).Layer r)
    (B' : (VirtualTangleDiagram.ofLinkDiagram D').Layer r')
    (x : D.Circle (layerState B) → KhovanovLabel) (y : D'.Circle (layerState B') → KhovanovLabel) :
    familyCoeff f (⟨layerState B, x⟩ : KhovanovGenerator D.toUnorientedDiagram)
        (⟨layerState B', y⟩ : KhovanovGenerator D'.toUnorientedDiagram) =
      (-1) ^ ((layerState B).card.choose 2 + (layerState B').card.choose 2) *
        entryValue (hD := hD) (hD' := hD') (f r r' B B') x y := by
  obtain ⟨B, rfl⟩ := B
  obtain ⟨B', rfl⟩ := B'
  rfl

variable {R}

/-- A family has no coefficient between degrees where it vanishes. -/
theorem familyCoeff_eq_zero (f : FormalFamily hD hD') {g : KhovanovGenerator D.toUnorientedDiagram}
    {g' : KhovanovGenerator D'.toUnorientedDiagram}
    (h : f g.homologicalDegree g'.homologicalDegree = 0) : familyCoeff f g g' = 0 := by
  rw [familyCoeff, h]
  exact mul_eq_zero_of_right _ (entryValue_zero (hD := hD) (hD' := hD') _ _)

theorem familyCoeff_add (f k : FormalFamily hD hD') (g : KhovanovGenerator D.toUnorientedDiagram)
    (g' : KhovanovGenerator D'.toUnorientedDiagram) :
    familyCoeff (fun r r' => f r r' + k r r') g g' = familyCoeff f g g' + familyCoeff k g g' :=
  (congrArg (_ * ·) (entryValue_add (hD := hD) (hD' := hD') _ _ _ _)).trans (mul_add _ _ _)

theorem familyChains_add (f k : FormalFamily hD hD') :
    familyChains R (fun r r' => f r r' + k r r') = familyChains R f + familyChains R k := by
  rw [familyChains, familyChains, familyChains, ← Matrix.mulVecLin_add]
  congr 1
  ext g' g
  simp [familyCoeff_add]

theorem familyChains_zero : familyChains R (0 : FormalFamily hD hD') = 0 := by
  rw [familyChains, ← Matrix.mulVecLin_zero]
  congr 1
  ext g' g
  simp [familyCoeff_eq_zero (0 : FormalFamily hD hD') (g := g) (g' := g') rfl]

theorem familyChains_neg (f : FormalFamily hD hD') :
    familyChains R (fun r r' => -f r r') = -familyChains R f := by
  refine eq_neg_of_add_eq_zero_right ((familyChains_add f _).symm.trans ?_)
  simp only [add_neg_cancel]
  exact familyChains_zero

/-- A sum over generators of terms that vanish off one degree is a sum over its states and their
labellings. -/
theorem sum_generators_layer {M : Type*} [AddCommMonoid M] {D : LinkDiagram} (i : ℤ)
    (F : KhovanovGenerator D.toUnorientedDiagram → M)
    (hF : ∀ g, g.homologicalDegree ≠ i → F g = 0) :
    ∑ g, F g = ∑ B : (VirtualTangleDiagram.ofLinkDiagram D).Layer i,
      ∑ y : D.Circle (layerState B) → KhovanovLabel, F ⟨layerState B, y⟩ := by
  classical
  rw [← (KhovanovGenerator.equivSigma D.toUnorientedDiagram).symm.sum_comp, Fintype.sum_sigma,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun B : Finset (Fin D.numCrossings) => (B.card : ℤ) - D.numNegative = i),
    Finset.sum_eq_zero (s := Finset.univ.filter fun B : Finset (Fin D.numCrossings) =>
      ¬(B.card : ℤ) - D.numNegative = i) fun B hB => Finset.sum_eq_zero fun y _ =>
        hF _ (by exact (Finset.mem_filter.1 hB).2), add_zero,
    Finset.sum_subtype (p := fun B : Finset (Fin D.numCrossings) =>
      (B.card : ℤ) - D.numNegative = i) _ (by simp)]
  rfl

/-- A family that leads from each degree to one degree only composes with any other family by
composing matrices. -/
theorem familyChains_comp (f : FormalFamily hD hD') (k : FormalFamily hD' hD'') (σ : ℤ → ℤ)
    (hf : ∀ r r', r' ≠ σ r → f r r' = 0) :
    familyChains R k ∘ₗ familyChains R f = familyChains R fun r r'' => f r (σ r) ≫ k (σ r) r'' := by
  classical
  rw [familyChains, familyChains, familyChains, ← Matrix.mulVecLin_mul]
  congr 1
  ext g'' g
  simp only [Matrix.mul_apply, Matrix.of_apply]
  suffices h : ∑ g', familyCoeff f g g' * familyCoeff k g' g'' =
      familyCoeff (fun r r'' => f r (σ r) ≫ k (σ r) r'') g g'' by
    rw [← h, Int.cast_sum]
    exact Finset.sum_congr rfl fun g' _ => by rw [mul_comm, Int.cast_mul]
  rw [sum_generators_layer (σ g.homologicalDegree) _ fun g' hg' => by
    rw [familyCoeff_eq_zero f (hf _ _ hg'), zero_mul]]
  obtain ⟨B₀, x⟩ := g
  obtain ⟨B₂, z⟩ := g''
  let r : ℤ := (B₀.card : ℤ) - D.numNegative
  let r'' : ℤ := (B₂.card : ℤ) - D''.numNegative
  let i : (VirtualTangleDiagram.ofLinkDiagram D).Layer r := ⟨B₀, rfl⟩
  let l : (VirtualTangleDiagram.ofLinkDiagram D'').Layer r'' := ⟨B₂, rfl⟩
  have hentry : familyCoeff (fun r r'' => f r (σ r) ≫ k (σ r) r'')
      (⟨B₀, x⟩ : KhovanovGenerator D.toUnorientedDiagram) ⟨B₂, z⟩ =
      (-1) ^ (B₀.card.choose 2 + B₂.card.choose 2) *
        ∑ B : (VirtualTangleDiagram.ofLinkDiagram D').Layer (σ r),
          ∑ y, entryValue (hD := hD) (hD' := hD') (f r (σ r) i B) x y *
            entryValue (hD := hD') (hD' := hD'') (k (σ r) r'' B l) y z := by
    refine congrArg (_ * ·) (((congrArg (fun e => entryValue (hD := hD) (hD' := hD'') e x z)
      (Mat_.comp_apply (f r (σ r)) (k (σ r) r'') i l)).trans
        (entryValue_sum _ _ x z)).trans ?_)
    exact Finset.sum_congr rfl fun B _ => entryValue_comp _ _ x z
  refine Eq.trans ?_ hentry.symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact (congrArg₂ (· * ·) (familyCoeff_layer f i B x y) (familyCoeff_layer k B l y z)).trans
    (mul_neg_one_pow_cancel _ _ _ _ _)

/-- The differential of a formal bracket is the Khovanov differential. -/
theorem familyChains_differential (hP : D.IsPlanar) :
    familyChains R (hD := hD) (hD' := hD) ((VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD).d =
      khovanovDifferential R D := by
  classical
  rw [familyChains, khovanovDifferential, bracketDifferential]
  congr 1
  ext g' g
  simp only [Matrix.of_apply]
  have hcast : ((KhovanovGenerator.differentialCoeff (0 : ℤ) 0 g g' : ℤ) : R) =
      KhovanovGenerator.differentialCoeff (0 : R) 0 g g' :=
    (Int.cast_sum _ _).trans (Finset.sum_congr rfl fun a _ => by split <;> simp [cast_edgeCoeff])
  obtain ⟨B, x⟩ := g
  obtain ⟨B', y⟩ := g'
  set C := VirtualTangleDiagram.ofLinkDiagram D
  by_cases hr : (B'.card : ℤ) = B.card + 1
  · let r : ℤ := (B.card : ℤ) - D.numNegative
    let i : C.Layer r := ⟨B, rfl⟩
    let j : C.Layer (r + 1) := ⟨B', by show (B'.card : ℤ) - D.numNegative = _; omega⟩
    have hentry : (C.bracket ℤ hD).d r (r + 1) i j = edgeEntry ℤ hD B B' :=
      VirtualTangleDiagram.bracketAlong_d hD (fun _ => Equiv.refl _) r i j
    have hfam : familyCoeff ((C.bracket ℤ hD).d) (⟨B, x⟩ : KhovanovGenerator D.toUnorientedDiagram)
        ⟨B', y⟩ = (-1) ^ (B.card.choose 2 + B'.card.choose 2) *
          ((-1) ^ B.card * KhovanovGenerator.differentialCoeff (0 : ℤ) 0
            (⟨B, x⟩ : KhovanovGenerator D.toUnorientedDiagram) ⟨B', y⟩) :=
      (familyCoeff_layer _ i j x y).trans (congrArg (_ * ·)
        ((congrArg (fun e => entryValue (hD := hD) (hD' := hD) e x y) hentry).trans
          (entryValue_edgeEntry hP B B' x y)))
    refine (congrArg (fun n : ℤ => (n : R)) (hfam.trans ?_)).trans hcast
    have hc : B'.card = B.card + 1 := by omega
    rw [hc, Nat.choose_succ_succ', Nat.choose_one_right, ← mul_assoc, ← pow_add,
      Even.neg_one_pow ⟨B.card + B.card.choose 2, by ring⟩, one_mul]
  · have h0 : familyCoeff ((C.bracket ℤ hD).d) ⟨B, x⟩ ⟨B', y⟩ = 0 := by
      rw [familyCoeff, (C.bracket ℤ hD).shape _ _ fun e => hr (by
        change (B.card : ℤ) - D.numNegative + 1 = B'.card - D.numNegative at e
        omega)]
      exact mul_eq_zero_of_right _ (entryValue_zero _ _)
    rw [h0, Int.cast_zero]
    symm
    refine Finset.sum_eq_zero fun a _ => if_neg ?_
    rintro ⟨ha, he⟩
    exact hr (by rw [show B' = insert a B from he, Finset.card_insert_of_notMem ha]; push_cast; rfl)

variable (R) in
/-- The map of Khovanov chains of a chain map of formal brackets. -/
def formalChains (φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
    (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD') :
    (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  familyChains R (hD := hD) (hD' := hD') (chainFamily φ)

theorem chainFamily_self (φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
    (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD') (r : ℤ) : chainFamily φ r r = φ.f r := by
  simp [chainFamily]

theorem chainFamily_of_ne (φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
    (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD') {r r' : ℤ} (h : r ≠ r') :
    chainFamily φ r r' = 0 :=
  dif_neg h

variable (φ ψ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
    (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD')

/-- A formal chain map gives a map that commutes with the Khovanov differentials. -/
theorem formalChains_comm (hP : D.IsPlanar) (hP' : D'.IsPlanar) :
    khovanovDifferential R D' ∘ₗ formalChains R φ =
      formalChains R φ ∘ₗ khovanovDifferential R D := by
  rw [← familyChains_differential (hD := hD) hP, ← familyChains_differential (hD := hD') hP',
    formalChains, familyChains_comp _ _ id fun r r' h => chainFamily_of_ne φ (Ne.symm h),
    familyChains_comp _ _ (· + 1) fun r r' h =>
      HomologicalComplex.shape _ _ _ fun e => h e.symm]
  congr 1
  funext r r''
  rw [id, chainFamily_self, φ.comm]
  by_cases h : r + 1 = r''
  · subst h
    rw [chainFamily_self]
  · rw [chainFamily_of_ne φ h, Limits.comp_zero,
      HomologicalComplex.shape _ _ _ h, Limits.zero_comp]

theorem formalChains_comp {E : LinkDiagram} {hE : (VirtualTangleDiagram.ofLinkDiagram E).IsPlanar}
    (χ : (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD' ⟶
      (VirtualTangleDiagram.ofLinkDiagram E).bracket ℤ hE) :
    formalChains R (φ ≫ χ) = formalChains R χ ∘ₗ formalChains R φ := by
  rw [formalChains, formalChains, formalChains,
    familyChains_comp _ _ id fun r r' h => chainFamily_of_ne φ (Ne.symm h)]
  congr 1
  funext r r''
  rw [id, chainFamily_self]
  by_cases h : r = r''
  · subst h
    rw [chainFamily_self, chainFamily_self]
    rfl
  · rw [chainFamily_of_ne _ h, chainFamily_of_ne _ h, Limits.comp_zero]

theorem formalChains_neg : formalChains R (-φ) = -formalChains R φ := by
  rw [formalChains, formalChains, ← familyChains_neg]
  congr 1
  funext r r'
  by_cases h : r = r'
  · subst h
    rw [chainFamily_self, chainFamily_self]
    rfl
  · rw [chainFamily_of_ne _ h, chainFamily_of_ne _ h, neg_zero]

theorem formalChains_id : formalChains R (hD := hD) (hD' := hD) (𝟙 _) = LinearMap.id := by
  classical
  rw [formalChains, familyChains, ← Matrix.mulVecLin_one]
  congr 1
  ext g' g
  simp only [Matrix.of_apply, Matrix.one_apply]
  set C := VirtualTangleDiagram.ofLinkDiagram D
  by_cases hh : g.homologicalDegree = g'.homologicalDegree
  swap
  · rw [familyCoeff_eq_zero _ (chainFamily_of_ne _ hh), Int.cast_zero,
      if_neg fun e : g' = g => hh (by rw [e])]
  obtain ⟨B, x⟩ := g
  obtain ⟨B', y⟩ := g'
  let r : ℤ := (B.card : ℤ) - D.numNegative
  let i : C.Layer r := ⟨B, rfl⟩
  let j : C.Layer r := ⟨B', hh.symm⟩
  have h1 : familyCoeff (chainFamily (𝟙 (C.bracket ℤ hD)))
      (⟨B, x⟩ : KhovanovGenerator D.toUnorientedDiagram) ⟨B', y⟩ =
      (-1) ^ (B.card.choose 2 + B'.card.choose 2) *
        entryValue (hD := hD) (hD' := hD) ((𝟙 (C.bracket ℤ hD) : _ ⟶ _).f r i j) x y :=
    (familyCoeff_layer _ i j x y).trans (congrArg (fun F => _ * entryValue (hD := hD) (hD' := hD)
      (F i j) x y) (chainFamily_self _ r))
  rw [h1]
  by_cases hB : B = B'
  · subst hB
    have h2 : ((𝟙 (C.bracket ℤ hD) : _ ⟶ _).f r) i j = 𝟙 _ :=
      Mat_.id_apply_self ((C.bracket ℤ hD).X r) i
    have hv : entryValue (hD := hD) (hD' := hD) ((𝟙 (C.bracket ℤ hD) : _ ⟶ _).f r i j) x y =
        if x = y then 1 else 0 :=
      (congrArg (fun e => entryValue (hD := hD) (hD' := hD) e x y) h2).trans (entryValue_id x y)
    rw [Even.neg_one_pow ⟨_, rfl⟩, one_mul, hv]
    simp [eq_comm]
  · have h2 : ((𝟙 (C.bracket ℤ hD) : _ ⟶ _).f r) i j = 0 :=
      Mat_.id_apply_of_ne ((C.bracket ℤ hD).X r) i j fun e => hB (congrArg Subtype.val e)
    have hv : entryValue (hD := hD) (hD' := hD) ((𝟙 (C.bracket ℤ hD) : _ ⟶ _).f r i j) x y = 0 :=
      (congrArg (fun e => entryValue (hD := hD) (hD' := hD) e x y) h2).trans (entryValue_zero x y)
    rw [hv]
    simp [show (⟨B', y⟩ : KhovanovGenerator D.toUnorientedDiagram) ≠ ⟨B, x⟩ from
      fun e => hB (congrArg KhovanovGenerator.state e).symm]

/-- Homotopic formal chain maps give maps that differ by `d l + l d`. -/
theorem exists_formalChains_eq_add (hP : D.IsPlanar) (hP' : D'.IsPlanar) (h : Homotopy φ ψ) :
    ∃ l, formalChains R φ - formalChains R ψ =
      khovanovDifferential R D' ∘ₗ l + l ∘ₗ khovanovDifferential R D := by
  refine ⟨familyChains R (hD := hD) (hD' := hD') h.hom, ?_⟩
  rw [← familyChains_differential (hD := hD) hP, ← familyChains_differential (hD := hD') hP',
    familyChains_comp h.hom _ (fun r => r - 1) fun r r' hne =>
      h.zero r r' fun e => hne (by change r' + 1 = r at e; omega),
    familyChains_comp _ h.hom (· + 1) fun r r' hne =>
      HomologicalComplex.shape _ _ _ fun e => hne e.symm,
    sub_eq_iff_eq_add', formalChains, formalChains, ← familyChains_add, ← familyChains_add]
  congr 1
  funext r r'
  by_cases hr : r = r'
  · subst hr
    rw [chainFamily_self, chainFamily_self, h.comm r, dNext_eq h.hom (rfl : r + 1 = r + 1),
      prevD_eq h.hom (sub_add_cancel r 1)]
    abel
  · rw [chainFamily_of_ne _ hr, chainFamily_of_ne _ hr,
      HomologicalComplex.shape _ (r - 1) r' fun e => hr (by change r - 1 + 1 = r' at e; omega),
      h.zero (r + 1) r' fun e => hr (by change r' + 1 = r + 1 at e; omega)]
    simp

end LinkHomology

end Canon

end
