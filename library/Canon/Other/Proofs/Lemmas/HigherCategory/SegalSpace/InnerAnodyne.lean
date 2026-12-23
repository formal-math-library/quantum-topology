import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.DiscreteMapping
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

/-!
# Segal spaces restrict invertibly along inner anodyne extensions

For a discretely fibrant Segal space, the maps of simplicial sets along which restriction is a
trivial fibration contain the spines, are closed under the small object argument and cancel from
either side among monomorphisms. Inner horns are built from spines by adding inner faces, so
restriction along every inner anodyne extension is a trivial fibration.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.SimplicialSpace

variable {X : SimplicialSpace.{u}} {K L M : SSet.{u}}

/-- The maps of simplicial sets along which restriction into a simplicial space is a trivial
fibration. -/
def restrictionEquivalences (X : SimplicialSpace.{u}) : MorphismProperty SSet.{u} := fun _ _ c ↦
  (MorphismProperty.monomorphisms SSet.{u}).rlp (mapSpace.precomp (discreteSpaceMap c) X)

/-- Restriction along a composite of two such maps is a trivial fibration. -/
theorem restrictionEquivalences_comp {c : K ⟶ L} {d : L ⟶ M}
    (hc : X.restrictionEquivalences c) (hd : X.restrictionEquivalences d) :
    X.restrictionEquivalences (c ≫ d) := by
  change MorphismProperty.rlp _ _
  rw [show discreteSpaceMap (c ≫ d) = discreteSpaceMap c ≫ discreteSpaceMap d from
    Functor.whiskerRight_comp _ _ _, mapSpace.precomp_comp]
  exact MorphismProperty.comp_mem _ _ _ hd hc

/-- An isomorphism is such a map. -/
theorem restrictionEquivalences_of_isIso (X : SimplicialSpace.{u}) (c : K ⟶ L) [IsIso c] :
    X.restrictionEquivalences c := by
  change MorphismProperty.rlp _ _
  have : IsIso (mapSpace.precomp (discreteSpaceMap c) X) := by
    refine ⟨mapSpace.precomp (discreteSpaceMap (inv c)) X, ?_, ?_⟩ <;>
      rw [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp] <;> simp
  exact MorphismProperty.of_isIso _ _

/-- Isomorphic maps restrict alike. -/
theorem restrictionEquivalences_iff_of_arrowIso {K' L' : SSet.{u}} {c : K ⟶ L} {c' : K' ⟶ L'}
    (e : Arrow.mk c ≅ Arrow.mk c') :
    X.restrictionEquivalences c ↔ X.restrictionEquivalences c' := by
  have key : ∀ {K L K' L' : SSet.{u}} {c : K ⟶ L} {c' : K' ⟶ L'} (_ : Arrow.mk c ≅ Arrow.mk c'),
      X.restrictionEquivalences c → X.restrictionEquivalences c' := by
    intro K L K' L' c c' e h
    have w : c' = e.inv.left ≫ c ≫ e.hom.right := by
      have := e.inv.w
      change e.inv.left ≫ c = c' ≫ e.inv.right at this
      rw [← Category.assoc, this, Category.assoc]
      exact ((congrArg (c' ≫ ·) (congrArg (fun φ ↦ Arrow.Hom.right φ) e.inv_hom_id)).trans
        (Category.comp_id c')).symm
    rw [w]
    exact restrictionEquivalences_comp (restrictionEquivalences_of_isIso X _)
      (restrictionEquivalences_comp h (restrictionEquivalences_of_isIso X _))
  exact ⟨key e, key e.symm⟩

/-- Such maps are stable under cobase change. -/
theorem restrictionEquivalences_of_isPushout {P Q R S : SSet.{u}} {a : P ⟶ Q} {b : P ⟶ R}
    {c : Q ⟶ S} {d : R ⟶ S} (sq : IsPushout a b c d) (h : X.restrictionEquivalences b) :
    X.restrictionEquivalences c :=
  MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
    (mapSpace.isPullback_precomp (isPushout_discreteSpaceMap sq) X).flip h

/-- Such maps are closed under the small object argument. -/
theorem restrictionEquivalences_of_llp_rlp {I : MorphismProperty SSet.{u}}
    (hI : I ≤ X.restrictionEquivalences) {c : K ⟶ L} (hc : I.rlp.llp c) :
    X.restrictionEquivalences c := fun _ _ i hi ↦ by
  refine (mapSpace.hasLiftingProperty_precomp_iff i _).2
    ((discreteSpaceAdjunction.hasLiftingProperty_iff c _).2 (hc _ fun _ _ f hf ↦ ?_))
  exact (discreteSpaceAdjunction.hasLiftingProperty_iff f _).1
    ((mapSpace.hasLiftingProperty_precomp_iff i _).1 (hI _ hf i hi))

namespace IsDiscretelyFibrant

variable (hF : X.IsDiscretelyFibrant)

include hF

/-- Mapping spaces out of discrete simplicial spaces are Kan complexes. -/
theorem kanComplex_mapSpace (K : SSet.{u}) : SSet.KanComplex (mapSpace (discreteSpace K) X) := by
  have : ∀ W, Unique (W ⟶ mapSpace (discreteSpace ((⊥ : K.Subcomplex) : SSet.{u})) X) := fun W ↦
    have : ∀ T, Unique (((⊥ : K.Subcomplex) : SSet.{u}) ⟶ T) := fun T ↦
      { default := SSet.Subcomplex.isInitialBot.to T
        uniq := fun _ ↦ SSet.Subcomplex.isInitialBot.hom_ext _ _ }
    ((mapSpace.cotensorEquiv W).trans (discreteSpaceAdjunction.homEquiv _ _)).unique
  let e := (IsTerminal.ofUnique
    (mapSpace (discreteSpace ((⊥ : K.Subcomplex) : SSet.{u})) X)).uniqueUpToIso terminalIsTerminal
  have he : Fibration e.hom := inferInstance
  have : SSet.KanComplex (mapSpace (discreteSpace ((⊥ : K.Subcomplex) : SSet.{u})) X) :=
    (isFibrant_iff _).2 (by rwa [terminal.hom_ext e.hom (terminal.from _)] at he)
  have := hF (⊥ : K.Subcomplex).ι (inferInstanceAs (Mono (⊥ : K.Subcomplex).ι))
  exact isFibrant_of_fibration (mapSpace.precomp (discreteSpaceMap (⊥ : K.Subcomplex).ι) X)

/-- Monomorphisms along which restriction is a weak equivalence give trivial fibrations. -/
theorem restrictionEquivalences_iff (c : K ⟶ L) [Mono c] :
    X.restrictionEquivalences c ↔
      IsWeakEquivalence (mapSpace.precomp (discreteSpaceMap c) X) := by
  have := hF c inferInstance
  have := hF.kanComplex_mapSpace K
  exact ⟨IsWeakEquivalence.of_rlp, IsWeakEquivalence.rlp_of_fibration⟩

/-- Such monomorphisms cancel from the left. -/
theorem restrictionEquivalences_right {c : K ⟶ L} {d : L ⟶ M} [Mono d]
    (hc : X.restrictionEquivalences c) (hcd : X.restrictionEquivalences (c ≫ d)) :
    X.restrictionEquivalences d := by
  refine (hF.restrictionEquivalences_iff d).2 ((IsWeakEquivalence.comp_iff_left
    (IsWeakEquivalence.of_rlp hc)).1 ?_)
  rw [← mapSpace.precomp_comp, ← Functor.whiskerRight_comp]
  exact .of_rlp hcd

/-- A Segal space restricts along the spines by trivial fibrations. -/
theorem restrictionEquivalences_spine (hX : X.IsSegalSpace) (m l : ℕ) :
    X.restrictionEquivalences (pairShape (frontIncl m l) (backIncl m l)).ι := by
  obtain ⟨e⟩ := nonempty_arrowIso_spineMap X m l
  exact (MorphismProperty.rlp _).arrow_mk_iso_iff e |>.2
    ((hF.isHomotopyPullback_iff hX.isKan m l).1 (hX.segal m l))

/-- A map of discretely fibrant Segal spaces which is a weak equivalence on objects and edges is
one at every level. -/
theorem isWeakEquivalence_app_of_segal {Y : SimplicialSpace.{u}} (F : X ⟶ Y) (hX : X.IsSegalSpace)
    (hG : Y.IsDiscretelyFibrant) (hY : Y.IsSegalSpace)
    (h₀ : IsWeakEquivalence (F.app (op ⦋0⦌))) (h₁ : IsWeakEquivalence (F.app (op ⦋1⦌))) (a : ℕ) :
    IsWeakEquivalence (F.app (op ⦋a⦌)) := by
  induction a with
  | zero => exact h₀
  | succ a ih =>
    rw [Nat.add_comm]
    have := fun b ↦ hX.isKan b
    have := fun b ↦ hY.isKan b
    have := hF.fibration_vertex 1 (Fin.last 1)
    have := hG.fibration_vertex 1 (Fin.last 1)
    have hX' := (hF.isHomotopyPullback_iff hX.isKan 1 a).1 (hX.segal 1 a)
    have hY' := (hG.isHomotopyPullback_iff hY.isKan 1 a).1 (hY.segal 1 a)
    have h := IsWeakEquivalence.pullback_map
      (F.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op)
      (F.naturality (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0).op)
      h₁ ih h₀
    refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_rlp hY')).1 ?_
    have e : F.app (op ⦋1 + a⦌) ≫ spineMap Y 1 a =
        spineMap X 1 a ≫ pullback.map _ _ _ _ _ _ _
          (F.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op)
          (F.naturality (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0).op) := by
      apply pullback.hom_ext <;>
        simp only [pairMap, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_fst_assoc, pullback.lift_snd_assoc] <;>
        exact (F.naturality _).symm
    rw [e]
    exact (IsWeakEquivalence.of_rlp hX').comp h

end IsDiscretelyFibrant

/-- Restriction along a map and along its product with a point are trivial fibrations alike. -/
theorem restrictionEquivalences_point_tensor_iff (c : K ⟶ L) :
    X.restrictionEquivalences ((Δ[0] : SSet.{u}) ◁ c) ↔ X.restrictionEquivalences c := by
  let e : ∀ T : SSet.{u}, (Δ[0] : SSet.{u}) ⊗ T ≅ T := fun T ↦
    { hom := CartesianMonoidalCategory.snd _ _
      inv := CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from T) (𝟙 T)
      hom_inv_id := CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) }
  exact restrictionEquivalences_iff_of_arrowIso (Arrow.isoMk (e K) (e L) (by simp [e]))

section Faces

open SSet.stdSimplex

variable {n : ℕ}

/-- An inclusion of subcomplexes along which restriction is a trivial fibration. -/
def RestrictsEquivalently (X : SimplicialSpace.{u}) (A B : (Δ[n] : SSet.{u}).Subcomplex) : Prop :=
  ∃ h : A ≤ B, X.restrictionEquivalences (SSet.Subcomplex.homOfLE h)

variable {A B C : (Δ[n] : SSet.{u}).Subcomplex}

/-- Such inclusions compose. -/
theorem RestrictsEquivalently.trans (h : X.RestrictsEquivalently A B)
    (h' : X.RestrictsEquivalently B C) : X.RestrictsEquivalently A C := by
  obtain ⟨h, hh⟩ := h
  obtain ⟨h', hh'⟩ := h'
  exact ⟨h.trans h', SSet.Subcomplex.homOfLE_comp h h' ▸ restrictionEquivalences_comp hh hh'⟩

/-- Such inclusions cancel from the right. -/
theorem RestrictsEquivalently.of_trans_right (hF : X.IsDiscretelyFibrant) (hBC : B ≤ C)
    (h : X.RestrictsEquivalently A B) (h' : X.RestrictsEquivalently A C) :
    X.RestrictsEquivalently B C := by
  obtain ⟨_, hh⟩ := h
  obtain ⟨_, hh'⟩ := h'
  exact ⟨hBC, hF.restrictionEquivalences_right (d := SSet.Subcomplex.homOfLE hBC) hh
    (by rw [SSet.Subcomplex.homOfLE_comp]; exact hh')⟩

/-- Such inclusions are stable under unions. -/
theorem RestrictsEquivalently.sup (h : X.RestrictsEquivalently (A ⊓ C) C) :
    X.RestrictsEquivalently A (A ⊔ C) := by
  obtain ⟨_, hh⟩ := h
  have sq : SSet.Subcomplex.BicartSq (A ⊓ C) A C (A ⊔ C) := ⟨rfl, rfl⟩
  exact ⟨le_sup_left, restrictionEquivalences_of_isPushout sq.isPushout hh⟩

/-- The image of a face under an injective map of ordinals is a face. -/
theorem image_face {m : ℕ} (f : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) [Mono f]
    (U : Finset (Fin (m + 1))) :
    SSet.Subcomplex.image (face U) (SSet.stdSimplex.{u}.map f) = face (U.image f.toOrderHom) := by
  ext ⟨d⟩ x
  induction d using SimplexCategory.rec with | _ d
  rw [mem_face_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    exact Finset.mem_image_of_mem _ ((mem_face_iff _ y).1 hy i)
  · intro hx
    choose g hg using fun i ↦ Finset.mem_image.1 (hx i)
    have hf : StrictMono f.toOrderHom := f.toOrderHom.monotone.strictMono_of_injective
      (SimplexCategory.mono_iff_injective.1 inferInstance)
    refine ⟨objEquiv.symm (SimplexCategory.Hom.mk ⟨g, fun i j hij ↦ hf.le_iff_le.1 ?_⟩), ?_, ?_⟩
    · rw [(hg i).2, (hg j).2]
      exact monotone_apply x hij
    · exact (mem_face_iff _ _).2 fun i ↦ (hg i).1
    · exact SSet.stdSimplex.ext _ _ fun i ↦ (hg i).2

/-- The image of a standard simplex under an injective map of ordinals is a face. -/
theorem range_stdSimplexMap {a : SimplexCategory} (f : a ⟶ ⦋n⦌) [Mono f] :
    SSet.Subcomplex.range (SSet.stdSimplex.{u}.map f) =
      face (Finset.univ.image f.toOrderHom) := by
  induction a using SimplexCategory.rec with | _ m
  rw [← SSet.Subcomplex.image_top, ← face_univ, image_face]

/-- A subcomplex of a simplex and its image in a face include alike. -/
theorem nonempty_arrowIso_image {a : SimplexCategory} (f : a ⟶ ⦋n⦌) [Mono f]
    (A : (SSet.stdSimplex.{u}.obj a).Subcomplex) :
    ∃ h : A.image (SSet.stdSimplex.{u}.map f) ≤
        SSet.Subcomplex.range (SSet.stdSimplex.{u}.map f),
      Nonempty (Arrow.mk A.ι ≅ Arrow.mk (SSet.Subcomplex.homOfLE h)) := by
  have := mono_stdSimplexMap f
  let p := SSet.stdSimplex.{u}.map f
  have : Mono (A.toImage p) := mono_of_mono_fac (A.toImage_ι p)
  have : IsIso (A.toImage p) := isIso_of_mono_of_epi _
  refine ⟨fun d _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩, ⟨Arrow.isoMk (asIso (A.toImage p))
    (asIso (SSet.Subcomplex.toRange p)) (by rw [← cancel_mono (SSet.Subcomplex.range p).ι]; rfl)⟩⟩

/-- Restriction along a subcomplex of a simplex agrees with restriction along its image in a
face. -/
theorem restrictsEquivalently_image {a : SimplexCategory} (f : a ⟶ ⦋n⦌) [Mono f]
    (A : (SSet.stdSimplex.{u}.obj a).Subcomplex) (h : X.restrictionEquivalences A.ι) :
    X.RestrictsEquivalently (A.image (SSet.stdSimplex.{u}.map f))
      (SSet.Subcomplex.range (SSet.stdSimplex.{u}.map f)) := by
  obtain ⟨hle, ⟨e⟩⟩ := nonempty_arrowIso_image f A
  exact ⟨hle, (restrictionEquivalences_iff_of_arrowIso e).1 h⟩

/-- Unions of subcomplexes meet termwise. -/
theorem subcomplex_sup_inf (A B C : (Δ[n] : SSet.{u}).Subcomplex) :
    (A ⊔ B) ⊓ C = A ⊓ C ⊔ B ⊓ C := by
  ext d x
  exact or_and_right

/-- A face is obtained by inner anodyne extensions from the union of its parts below and above
one of its vertices and some of its facets opposite other vertices. -/
theorem innerAnodyne_facets : ∀ (c k : ℕ) (T S : Finset (Fin (n + 1))) {p : Fin (n + 1)},
    T.card ≤ c → p ∈ T → S ⊆ T.erase p → (T.erase p \ S).card = k →
      ∃ h : face (T.filter (· ≤ p)) ⊔ face (T.filter (p ≤ ·)) ⊔
          S.sup (fun j ↦ face (T.erase j)) ≤ (face T : (Δ[n] : SSet.{u}).Subcomplex),
        SSet.innerAnodyneExtensions (SSet.Subcomplex.homOfLE h)
  | 0, _, T, _, _, hc, hp, _, _ => by
    exact absurd hp (by simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)])
  | c + 1, k, T, S, p, hc, hp, hS, hk => by
    have hle : face (T.filter (· ≤ p)) ⊔ face (T.filter (p ≤ ·)) ⊔
        S.sup (fun j ↦ face (T.erase j)) ≤ (face T : (Δ[n] : SSet.{u}).Subcomplex) :=
      sup_le (sup_le ((face_le_face_iff _ _).2 (T.filter_subset _))
        ((face_le_face_iff _ _).2 (T.filter_subset _)))
        (Finset.sup_le fun j _ ↦ (face_le_face_iff _ _).2 (T.erase_subset _))
    refine ⟨hle, ?_⟩
    match k with
    | k + 1 =>
      obtain ⟨j, hj⟩ := Finset.card_pos.1 (hk.symm ▸ k.succ_pos : 0 < (T.erase p \ S).card)
      obtain ⟨hjT', hjS⟩ := Finset.mem_sdiff.1 hj
      obtain ⟨hjp, hjT⟩ := Finset.mem_erase.1 hjT'
      have hS' : S ⊆ (T.erase j).erase p := fun x hx ↦ by
        obtain ⟨hxp, hxT⟩ := Finset.mem_erase.1 (hS hx)
        simp [hxp, hxT, ne_of_mem_of_not_mem hx hjS]
      obtain ⟨hi, hi'⟩ := innerAnodyne_facets c _ (T.erase j) S
        (by rw [Finset.card_erase_of_mem hjT]; omega) (Finset.mem_erase.2 ⟨hjp.symm, hp⟩) hS' rfl
      obtain ⟨hn, hn'⟩ := innerAnodyne_facets (c + 1) k T (insert j S) hc hp
        (Finset.insert_subset hjT' hS)
        (by rw [Finset.sdiff_insert, Finset.card_erase_of_mem hj, hk, Nat.add_sub_cancel])
      have e : (face (T.filter (· ≤ p)) ⊔ face (T.filter (p ≤ ·)) ⊔
          S.sup (fun i ↦ face (T.erase i))) ⊓ face (T.erase j) =
          (face ((T.erase j).filter (· ≤ p)) ⊔ face ((T.erase j).filter (p ≤ ·)) ⊔
            S.sup (fun i ↦ face ((T.erase j).erase i)) : (Δ[n] : SSet.{u}).Subcomplex) := by
        rw [subcomplex_sup_inf, subcomplex_sup_inf, face_inter_face, face_inter_face,
          Finset.apply_sup_eq_sup_comp (· ⊓ face (T.erase j))
            (fun _ _ ↦ subcomplex_sup_inf _ _ _) (bot_inf_eq _)]
        congr 1
        · congr 2 <;>
          · ext x
            simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_erase, Finset.mem_filter]
            tauto
        · refine Finset.sup_congr rfl fun i _ ↦ (face_inter_face _ _).trans (congrArg face ?_)
          ext x
          simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_erase]
          tauto
      have hsup : (face (T.filter (· ≤ p)) ⊔ face (T.filter (p ≤ ·)) ⊔
          S.sup (fun i ↦ face (T.erase i))) ⊔ face (T.erase j) =
          (face (T.filter (· ≤ p)) ⊔ face (T.filter (p ≤ ·)) ⊔
            (insert j S).sup (fun i ↦ face (T.erase i)) : (Δ[n] : SSet.{u}).Subcomplex) := by
        rw [Finset.sup_insert, sup_assoc, sup_comm (S.sup _)]
      have sq : SSet.Subcomplex.BicartSq
          (face ((T.erase j).filter (· ≤ p)) ⊔ face ((T.erase j).filter (p ≤ ·)) ⊔
            S.sup (fun i ↦ face ((T.erase j).erase i)))
          (face (T.filter (· ≤ p)) ⊔ face (T.filter (p ≤ ·)) ⊔
            S.sup (fun i ↦ face (T.erase i)))
          (face (T.erase j)) (face (T.filter (· ≤ p)) ⊔ face (T.filter (p ≤ ·)) ⊔
            (insert j S).sup (fun i ↦ face (T.erase i))) := ⟨hsup, e⟩
      rw [← SSet.Subcomplex.homOfLE_comp sq.le₂₄ hn]
      exact MorphismProperty.comp_mem _ _ _
        (MorphismProperty.of_isPushout sq.isPushout hi') hn'
    | 0 =>
      obtain rfl : S = T.erase p :=
        Finset.Subset.antisymm hS (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hk))
      by_cases hpT : T.filter (· ≤ p) = T ∨ T.filter (p ≤ ·) = T
      · have : IsIso (SSet.Subcomplex.homOfLE hle) := by
          have : Epi (SSet.Subcomplex.homOfLE hle) := by
            have : ∀ d, Epi ((SSet.Subcomplex.homOfLE hle).app d) := fun d ↦
              (epi_iff_surjective _).2 fun ⟨x, hx⟩ ↦ ⟨⟨x, Or.inl (hpT.imp
                (fun h ↦ show x ∈ (face (T.filter (· ≤ p))).obj d by rw [h]; exact hx)
                (fun h ↦ show x ∈ (face (T.filter (p ≤ ·))).obj d by rw [h]; exact hx))⟩, rfl⟩
            exact NatTrans.epi_of_epi_app _
          exact isIso_of_mono_of_epi _
        exact SSet.innerAnodyneExtensions.of_isIso _
      rw [not_or] at hpT
      obtain ⟨b, hb, hb'⟩ : ∃ b ∈ T, p < b := by
        by_contra h
        push Not at h
        exact hpT.1 (Finset.filter_true_of_mem h)
      obtain ⟨a, ha, ha'⟩ : ∃ a ∈ T, a < p := by
        by_contra h
        push Not at h
        exact hpT.2 (Finset.filter_true_of_mem h)
      obtain ⟨l, hl⟩ : ∃ l, T.card = l + 1 + 1 := ⟨T.card - 2, by
        have := Finset.card_le_card (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
        rw [Finset.card_pair (ha'.trans hb').ne] at this
        omega⟩
      let o := T.orderEmbOfFin hl
      let f : (⦋l + 1⦌ : SimplexCategory) ⟶ ⦋n⦌ := SimplexCategory.Hom.mk o.toOrderHom
      have : Mono f := SimplexCategory.mono_iff_injective.2 o.injective
      have hT : Finset.univ.image o = T := T.image_orderEmbOfFin_univ hl
      have surj : ∀ x ∈ T, ∃ i, o i = x := fun x hx ↦ by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hT.symm ▸ hx)
        exact ⟨i, hi⟩
      obtain ⟨q, rfl⟩ := surj p hp
      obtain ⟨a, rfl⟩ := surj a ha
      obtain ⟨b, rfl⟩ := surj b hb
      have hq₀ : 0 < q := (Fin.zero_le a).trans_lt (o.lt_iff_lt.1 ha')
      have hq₁ : q < Fin.last (l + 1) := (o.lt_iff_lt.1 hb').trans_le (Fin.le_last b)
      obtain ⟨hh, ⟨e⟩⟩ := nonempty_arrowIso_image f Λ[l + 1, q]
      have hin := (SSet.innerAnodyneExtensions.arrow_mk_iso_iff e).1
        (SSet.innerAnodyneExtensions.horn_ι hq₀ hq₁)
      have hr : SSet.Subcomplex.range (SSet.stdSimplex.{u}.map f) = face T :=
        (range_stdSimplexMap f).trans (congrArg face hT)
      have hface : ∀ i, SSet.Subcomplex.image (face {i}ᶜ) (SSet.stdSimplex.{u}.map f) =
          face (T.erase (o i)) := fun i ↦ by
        rw [image_face, Finset.compl_singleton]
        exact congrArg face ((Finset.image_erase o.injective _ _).trans
          (congrArg (fun F ↦ F.erase (o i)) hT))
      have hA : SSet.Subcomplex.image Λ[l + 1, q] (SSet.stdSimplex.{u}.map f) =
          face (T.filter (· ≤ o q)) ⊔ face (T.filter (o q ≤ ·)) ⊔
            (T.erase (o q)).sup (fun j ↦ face (T.erase j)) := by
        rw [SSet.horn_eq_iSup, SSet.Subcomplex.image_iSup]
        simp only [hface]
        refine le_antisymm (iSup_le fun i ↦ le_sup_of_le_right (Finset.le_sup
          (f := fun j ↦ face (T.erase j)) (Finset.mem_erase.2
            ⟨fun h ↦ i.2 (o.injective h), T.orderEmbOfFin_mem hl _⟩)))
          (sup_le (sup_le ?_ ?_) (Finset.sup_le fun j hj ↦ ?_))
        · refine le_iSup_of_le ⟨Fin.last _, fun h ↦ hq₁.ne (Set.mem_singleton_iff.1 h).symm⟩
            ((face_le_face_iff _ _).2 fun x hx ↦ ?_)
          obtain ⟨hx, hx'⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_erase.2 ⟨(hx'.trans_lt (o.lt_iff_lt.2 hq₁)).ne, hx⟩
        · refine le_iSup_of_le ⟨0, fun h ↦ hq₀.ne (Set.mem_singleton_iff.1 h)⟩
            ((face_le_face_iff _ _).2 fun x hx ↦ ?_)
          obtain ⟨hx, hx'⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_erase.2 ⟨((o.lt_iff_lt.2 hq₀).trans_le hx').ne', hx⟩
        · obtain ⟨hjp, hjT⟩ := Finset.mem_erase.1 hj
          obtain ⟨i, rfl⟩ := surj j hjT
          exact le_iSup_of_le ⟨i, fun h ↦ hjp (by rw [Set.mem_singleton_iff.1 h])⟩ le_rfl
      have key : ∀ (A B : (Δ[n] : SSet.{u}).Subcomplex) (h : A ≤ B),
          A = SSet.Subcomplex.image Λ[l + 1, q] (SSet.stdSimplex.{u}.map f) →
          B = SSet.Subcomplex.range (SSet.stdSimplex.{u}.map f) →
          SSet.innerAnodyneExtensions (SSet.Subcomplex.homOfLE h) := fun A B h hA hB ↦ by
        subst hA hB
        exact hin
      exact key _ _ hle hA.symm hr.symm

/-- The union of a front and a back face of a simplex is inner anodyne in it. -/
theorem innerAnodyne_spine (m l : ℕ) :
    SSet.innerAnodyneExtensions.{u} (pairShape (frontIncl m l) (backIncl m l)).ι := by
  let p : Fin (m + l + 1) := ⟨m, by omega⟩
  obtain ⟨h, hh⟩ := innerAnodyne_facets (n := m + l) _ _ Finset.univ ∅ le_rfl
    (Finset.mem_univ p) (Finset.empty_subset _) rfl
  have hm₁ : Mono (frontIncl m l) := SimplexCategory.mono_iff_injective.2 fun i j h ↦
    Fin.ext (congrArg Fin.val h :)
  have hm₂ : Mono (backIncl m l) := SimplexCategory.mono_iff_injective.2 fun i j h ↦
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : m + (i : ℕ) = m + (j : ℕ)))
  have e : pairShape (frontIncl m l) (backIncl m l) = face (Finset.univ.filter (· ≤ p)) ⊔
      face (Finset.univ.filter (p ≤ ·)) ⊔
        (∅ : Finset (Fin (m + l + 1))).sup (fun j ↦ face (Finset.univ.erase j)) := by
    rw [Finset.sup_empty, sup_bot_eq]
    refine congrArg₂ (· ⊔ ·) ((range_stdSimplexMap _).trans (congrArg face ?_))
      ((range_stdSimplexMap _).trans (congrArg face ?_))
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        have hi : (i : ℕ) < m + 1 := i.isLt
        exact Fin.le_def.2 (show (i : ℕ) ≤ m by omega)
      · intro hx
        have hx' : (x : ℕ) ≤ m := hx
        exact ⟨⟨x, show (x : ℕ) < m + 1 by omega⟩, Fin.ext rfl⟩
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        exact Fin.le_def.2 (Nat.le_add_right m (i : ℕ))
      · intro hx
        have hx' : m ≤ (x : ℕ) := hx
        have hlt : (x : ℕ) < m + l + 1 := x.isLt
        exact ⟨⟨x - m, show (x : ℕ) - m < l + 1 by omega⟩,
          Fin.ext (show m + ((x : ℕ) - m) = x by omega)⟩
  have : IsIso (face Finset.univ : (Δ[m + l] : SSet.{u}).Subcomplex).ι := by
    have htop : (face Finset.univ : (Δ[m + l] : SSet.{u}).Subcomplex) = ⊤ := face_univ _
    rw [htop]
    infer_instance
  have key := MorphismProperty.comp_mem _ _ _ hh (SSet.innerAnodyneExtensions.of_isIso
    (face Finset.univ : (Δ[m + l] : SSet.{u}).Subcomplex).ι)
  rw [SSet.Subcomplex.homOfLE_ι] at key
  exact e ▸ key

variable (hF : X.IsDiscretelyFibrant) (hX : X.IsSegalSpace)

include hF hX

/-- Restriction from a face to the union of its first edge and its face opposite the first
vertex. -/
theorem restrictsEquivalently_spine (T : Finset (Fin (n + 1))) {t₀ t₁ : Fin (n + 1)}
    (h₀ : IsLeast (T : Set (Fin (n + 1))) t₀)
    (h₁ : IsLeast ((T.erase t₀ : Finset _) : Set (Fin (n + 1))) t₁) :
    X.RestrictsEquivalently (face {t₀, t₁} ⊔ face (T.erase t₀)) (face T) := by
  have hne : t₁ ≠ t₀ := Finset.ne_of_mem_erase h₁.1
  obtain ⟨l, hl⟩ : ∃ l, T.card = 1 + l + 1 := ⟨T.card - 2, by
    have : ({t₀, t₁} : Finset _).card ≤ T.card := Finset.card_le_card (by
      exact Finset.insert_subset h₀.1 (Finset.singleton_subset_iff.2
          (Finset.mem_of_mem_erase h₁.1)))
    rw [Finset.card_pair hne.symm] at this
    omega⟩
  let o := T.orderEmbOfFin hl
  let f : (⦋1 + l⦌ : SimplexCategory) ⟶ ⦋n⦌ := SimplexCategory.Hom.mk o.toOrderHom
  have : Mono f := SimplexCategory.mono_iff_injective.2 o.injective
  have hT : Finset.univ.image o = T := T.image_orderEmbOfFin_univ hl
  have mem : ∀ i, o i ∈ T := fun i ↦ T.orderEmbOfFin_mem hl i
  have e₀ : o 0 = t₀ := le_antisymm
    (by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hT.symm ▸ h₀.1)
      exact hi ▸ o.monotone (Fin.zero_le i))
    (h₀.2 (mem 0))
  have e₁ : o 1 = t₁ := by
    refine le_antisymm ?_ (h₁.2 (Finset.mem_erase.2 ⟨?_, mem 1⟩))
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hT.symm ▸ Finset.mem_of_mem_erase h₁.1)
      refine hi ▸ o.monotone (Fin.one_le_of_ne_zero fun h ↦ hne ?_)
      rw [← hi, h, e₀]
    · rw [← e₀]
      exact fun h ↦ absurd (o.injective h) (by simp)
  have hm₁ : Mono (frontIncl 1 l) := SimplexCategory.mono_iff_injective.2 fun i j h ↦
    Fin.ext (congrArg Fin.val h :)
  have hm₂ : Mono (backIncl 1 l) := SimplexCategory.mono_iff_injective.2 fun i j h ↦
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : 1 + (i : ℕ) = 1 + (j : ℕ)))
  have := restrictsEquivalently_image f _ (hF.restrictionEquivalences_spine hX 1 l)
  have hfront : Finset.univ.image (frontIncl 1 l ≫ f).toOrderHom = {t₀, t₁} := by
    have : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    change Finset.image (o ∘ _) (Finset.univ : Finset (Fin 2)) = _
    rw [this, Finset.image_insert, Finset.image_singleton, ← e₀, ← e₁]
    have h₂ : ∀ i : Fin 2, (o ∘ (frontIncl 1 l).toOrderHom) i = o (i.castLE (by omega)) :=
      fun _ ↦ rfl
    simp only [h₂]
    congr
    exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  have hback : Finset.univ.image (backIncl 1 l ≫ f).toOrderHom = T.erase t₀ := by
    ext t
    rw [Finset.mem_erase, Finset.mem_image, ← hT, Finset.mem_image, ← e₀]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨fun h ↦ absurd ((Fin.ext_iff.1 (o.injective h)).trans (Fin.val_zero (1 + l + 1)))
          (Nat.ne_of_gt (Nat.lt_add_right _ Nat.one_pos)),
        _, Finset.mem_univ _, rfl⟩
    · rintro ⟨ht, i, -, rfl⟩
      have hi : (i : ℕ) ≠ 0 := fun h ↦ ht (congrArg o (Fin.ext h))
      exact ⟨⟨i - 1, by have := i.isLt; change _ < l + 1; omega⟩, Finset.mem_univ _,
        congrArg o (Fin.ext (show 1 + ((i : ℕ) - 1) = i by omega))⟩
  have hsup : ∀ (P Q : (SSet.stdSimplex.{u}.obj (⦋1 + l⦌ : SimplexCategory)).Subcomplex)
      (p : _ ⟶ (Δ[n] : SSet.{u})), (P ⊔ Q).image p = P.image p ⊔ Q.image p := fun P Q p ↦ by
    ext d x
    exact Set.ext_iff.1 (Set.image_union (p.app d) (P.obj d) (Q.obj d)) x
  rw [pairShape, hsup, ← SSet.Subcomplex.range_comp, ← SSet.Subcomplex.range_comp,
    ← SSet.stdSimplex.{u}.map_comp, ← SSet.stdSimplex.{u}.map_comp, range_stdSimplexMap,
        range_stdSimplexMap,
    range_stdSimplexMap, hfront, hback] at this
  exact hT ▸ this

/-- Restriction from a face to a union of its facets containing the two outer ones but not all
inner ones. -/
theorem restrictsEquivalently_facets : ∀ (c : ℕ) (T S : Finset (Fin (n + 1))),
    T.card ≤ c → S ⊂ T → ∀ {t₀ t : Fin (n + 1)}, IsLeast (T : Set (Fin (n + 1))) t₀ →
      IsGreatest (T : Set (Fin (n + 1))) t → t₀ ∈ S → t ∈ S →
      X.RestrictsEquivalently (S.sup fun j ↦ face (T.erase j)) (face T)
  | 0, T, S, hc, hST, _, _, _, _, h, _ => by
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hc)
    exact absurd hST (Finset.not_ssubset_empty S)
  | c + 1, T, S, hc, hST, t₀, t, h₀, ht, hS₀, hSt => by
    have hT2 : ∃ m ∈ T, m ≠ t₀ ∧ m ≠ t := by
      obtain ⟨m, hm, hm'⟩ := Finset.exists_of_ssubset hST
      exact ⟨m, hm, fun h ↦ hm' (h ▸ hS₀), fun h ↦ hm' (h ▸ hSt)⟩
    induction S using Finset.strongInduction with | _ S ih => ?_
    obtain ⟨m, hm, hm₀, hm₁⟩ := hT2
    by_cases hS : ∃ d ∈ S, d ≠ t₀ ∧ d ≠ t
    · obtain ⟨d, hd, hd₀, hd₁⟩ := hS
      have hS' : S.erase d ⊂ S := Finset.erase_ssubset hd
      have h' := ih _ hS' (hS'.trans hST) (Finset.mem_erase.2 ⟨hd₀.symm, hS₀⟩)
        (Finset.mem_erase.2 ⟨hd₁.symm, hSt⟩)
      have hdT : d ∈ T := hST.subset hd
      have hsub : S.erase d ⊂ T.erase d := by
        refine (Finset.ssubset_iff_of_subset (Finset.erase_subset_erase d hST.subset)).2 ?_
        obtain ⟨e, he, he'⟩ := Finset.exists_of_ssubset hST
        exact ⟨e, Finset.mem_erase.2 ⟨fun h ↦ he' (h ▸ hd), he⟩, fun h ↦
          he' (Finset.mem_of_mem_erase h)⟩
      have h'' := restrictsEquivalently_facets c (T.erase d) (S.erase d)
        (by rw [Finset.card_erase_of_mem hdT]; omega) hsub (t₀ := t₀) (t := t)
        ⟨Finset.mem_erase.2 ⟨hd₀.symm, h₀.1⟩, fun x hx ↦ h₀.2 (Finset.mem_of_mem_erase hx)⟩
        ⟨Finset.mem_erase.2 ⟨hd₁.symm, ht.1⟩, fun x hx ↦ ht.2 (Finset.mem_of_mem_erase hx)⟩
        (Finset.mem_erase.2 ⟨hd₀.symm, hS₀⟩) (Finset.mem_erase.2 ⟨hd₁.symm, hSt⟩)
      have e : (S.erase d).sup (fun j ↦ (face ((T.erase d).erase j) :
            (Δ[n] : SSet.{u}).Subcomplex)) =
          (S.erase d).sup (fun j ↦ face (T.erase j)) ⊓ face (T.erase d) := by
        rw [Finset.apply_sup_eq_sup_comp (· ⊓ face (T.erase d))
          (fun _ _ ↦ subcomplex_sup_inf _ _ _) (bot_inf_eq _)]
        refine Finset.sup_congr rfl fun j _ ↦ ?_
        change _ = face (T.erase j) ⊓ _
        rw [face_inter_face]
        congr 1
        ext x
        simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_erase]
        tauto
      rw [e] at h''
      have e' : (S.erase d).sup (fun j ↦ (face (T.erase j) : (Δ[n] : SSet.{u}).Subcomplex)) ⊔
          face (T.erase d) = S.sup fun j ↦ face (T.erase j) := by
        conv_rhs => rw [← Finset.insert_erase hd, Finset.sup_insert]
        exact sup_comm _ _
      have hle : (S.sup fun j ↦ (face (T.erase j) : (Δ[n] : SSet.{u}).Subcomplex)) ≤ face T :=
        Finset.sup_le fun j _ ↦ (face_le_face_iff _ _).2 (Finset.erase_subset _ _)
      exact (e' ▸ h''.sup).of_trans_right hF hle h'
    · obtain rfl : S = {t₀, t} := by
        refine Finset.Subset.antisymm (fun x hx ↦ ?_) ?_
        · by_contra hx'
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
          exact hS ⟨x, hx, hx'⟩
        · simp [Finset.insert_subset_iff, hS₀, hSt]
      rw [Finset.sup_insert, Finset.sup_singleton]
      obtain ⟨t₁, ht₁, ht₁'⟩ := (T.erase t₀).exists_min_image id
        ⟨m, Finset.mem_erase.2 ⟨hm₀, hm⟩⟩
      have h₁ : IsLeast ((T.erase t₀ : Finset _) : Set (Fin (n + 1))) t₁ :=
        ⟨ht₁, fun x hx ↦ ht₁' x hx⟩
      have ht₁t : t₁ ≠ t := fun h ↦ hm₁ (le_antisymm (ht.2 hm)
        (h ▸ ht₁' m (Finset.mem_erase.2 ⟨hm₀, hm⟩)))
      have hsub : ({t₀, t₁} : Finset (Fin (n + 1))) ⊆ T.erase t := by
        have : t₀ ≠ t := fun h ↦ hm₀ (le_antisymm (h ▸ ht.2 hm) (h₀.2 hm))
        exact Finset.insert_subset (Finset.mem_erase.2 ⟨this, h₀.1⟩)
          (Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨ht₁t, Finset.mem_of_mem_erase ht₁⟩))
      have ht₀ : IsLeast ((T.erase t : Finset _) : Set (Fin (n + 1))) t₀ :=
        ⟨hsub (by simp), fun x hx ↦ h₀.2 (Finset.mem_of_mem_erase hx)⟩
      have ht₁'' : IsLeast (((T.erase t).erase t₀ : Finset _) : Set (Fin (n + 1))) t₁ := by
        refine ⟨Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase ht₁, hsub (by simp)⟩, fun x hx ↦ ?_⟩
        exact ht₁' x (Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hx,
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)⟩)
      have h' := restrictsEquivalently_spine hF hX (T.erase t) ht₀ ht₁''
      have e : (face {t₀, t₁} ⊔ face (T.erase t₀)) ⊓ face (T.erase t) =
          (face {t₀, t₁} ⊔ face ((T.erase t).erase t₀) : (Δ[n] : SSet.{u}).Subcomplex) := by
        rw [subcomplex_sup_inf, face_inter_face, face_inter_face]
        congr 2
        · exact inf_eq_left.2 hsub
        · ext x
          simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_erase]
          tauto
      rw [← e] at h'
      have e' : face {t₀, t₁} ⊔ face (T.erase t₀) ⊔ face (T.erase t) =
          (face (T.erase t₀) ⊔ face (T.erase t) : (Δ[n] : SSet.{u}).Subcomplex) := by
        rw [sup_comm (face {t₀, t₁}), sup_assoc,
          sup_eq_right.2 ((face_le_face_iff _ _).2 hsub)]
      exact (e' ▸ h'.sup).of_trans_right hF
        (sup_le ((face_le_face_iff _ _).2 (Finset.erase_subset _ _))
          ((face_le_face_iff _ _).2 (Finset.erase_subset _ _)))
        (restrictsEquivalently_spine hF hX T h₀ h₁)

omit n

/-- Restriction along an inner anodyne extension into a discretely fibrant Segal space is a
trivial fibration. -/
theorem restrictionEquivalences_of_innerAnodyne {c : K ⟶ L}
    (hc : SSet.innerAnodyneExtensions c) : X.restrictionEquivalences c := by
  refine restrictionEquivalences_of_llp_rlp ?_ hc
  rintro _ _ _ hh
  simp only [SSet.innerHornInclusions_eq_iSup, MorphismProperty.iSup_iff] at hh
  obtain ⟨n, ⟨⟨i, h0, hn⟩⟩⟩ := hh
  have hS : ({i}ᶜ : Finset (Fin (n + 3))) ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.2 (by simp)
  obtain ⟨h, hh⟩ := restrictsEquivalently_facets hF hX (n + 3) Finset.univ ({i}ᶜ) (by simp) hS
    (t₀ := 0) (t := Fin.last (n + 2)) ⟨by simp, fun _ _ ↦ Fin.zero_le _⟩
    ⟨by simp, fun _ _ ↦ Fin.le_last _⟩ (by simp [h0.ne]) (by simp [hn.ne'])
  have e : (({i}ᶜ : Finset (Fin (n + 3))).sup fun j ↦
      (face (Finset.univ.erase j) : (Δ[n + 2] : SSet.{u}).Subcomplex)) = Λ[n + 2, i] := by
    rw [SSet.horn_eq_iSup]
    refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) (iSup_le fun j ↦ ?_)
    · have hj' : j ∈ ({i}ᶜ : Set (Fin (n + 3))) := fun h ↦
        (Finset.mem_compl.1 hj) (Finset.mem_singleton.2 h)
      refine le_iSup_of_le ⟨j, hj'⟩ (le_of_eq ?_)
      rw [Finset.compl_singleton]
    · have hj : j.1 ∈ ({i}ᶜ : Finset (Fin (n + 3))) :=
        Finset.mem_compl.2 fun h ↦ j.2 (Finset.mem_singleton.1 h)
      refine le_trans (le_of_eq ?_) (Finset.le_sup hj)
      rw [Finset.compl_singleton]
  have : IsIso (face Finset.univ : (Δ[n + 2] : SSet.{u}).Subcomplex).ι := by
    have htop : (face Finset.univ : (Δ[n + 2] : SSet.{u}).Subcomplex) = ⊤ := face_univ _
    rw [htop]
    infer_instance
  have key := restrictionEquivalences_comp hh
    (restrictionEquivalences_of_isIso _ (face Finset.univ : (Δ[n + 2] : SSet.{u}).Subcomplex).ι)
  rw [SSet.Subcomplex.homOfLE_ι] at key
  exact e ▸ key

end Faces

end Canon.SimplicialSpace
