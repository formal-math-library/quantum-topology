/-
The weight of a tetrahedron of a layer in the states of its faces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarComap
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.LayerCorners

/-!
# The weight of a tetrahedron of a layer

The tetrahedron over a triangle at `p` with the other corners `u` and `x`, negatively ordered
after `p`, weighs the state below conjugated by the states of the two vertical triangles against
the state above.

## Main definitions

* `ShortProofs.TuraevViroExtended.lowState`, `highState`: the two ends of a labelled layer.

## Main results

* `ShortProofs.TuraevViroExtended.restrictState_heq`: the states of a copy of a triangle at `p`.
* `ShortProofs.TuraevViroExtended.layerTetrahedron_weight`: the weight of a tetrahedron.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum TensorNetwork PreAbstractSimplicialComplex
open TuraevViro (DiscClosure label modelBasis)
open TuraevViro.RelativeComplex (LabelledState mapEdge mapTriangle)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {p : Fin n}

/-- A pair among the corners of a triangle is an edge. -/
theorem pair_mem_faces (t : K.OrdTriangle) {a b : Fin n}
    (ha : a ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Set (Fin n)))
    (hb : b ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Set (Fin n))) :
    ({a, b} : Finset (Fin n)) ∈ K.faces :=
  (K.isRelLowerSet_faces t.2.2.2).2
    (Finset.insert_subset_iff.2 ⟨by simpa using ha, Finset.singleton_subset_iff.2
      (by simpa using hb)⟩) (Finset.insert_nonempty _ _)

section Restrict

variable {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)} {f : Fin n → Fin m} (hf : StrictMono f)
  (hK : ∀ s ∈ K.faces, s.image f ∈ L.faces) (z : LabelledState k C L)
  {χ₀ : Fin n → Fin n → SimpleClass C} (σ₀ : Fin n → Fin n → Fin n → StateIndex k C)

/-- **The states of a copy of a triangle at `p`.** -/
theorem restrictState_heq (t : K.OrdTriangle) {u x : Fin n} (hu : p ≠ u) (hx : p ≠ x) (hux : u ≠ x)
    (hset : ({t.1.1, t.1.2.1, t.1.2.2} : Set (Fin n)) = {p, u, x})
    (h₀ : χ₀ u x = pairLabels k (z.restrict f hf hK k) u x)
    (h₀' : χ₀ x u = pairLabels k (z.restrict f hf hK k) u x) (h₁ h₂ h₃) :
    ((modelEdges k (pairLabels k z)).obj (f p) (f u) =
          starObj p u (pairLabels k (z.restrict f hf hK k) p u) ∧
        (modelEdges k (pairLabels k z)).obj (f p) (f x) =
          starObj p x (pairLabels k (z.restrict f hf hK k) p x) ∧
        (modelEdges k (pairLabels k z)).obj (f u) (f x) = (modelEdges k χ₀).obj u x) ∧
      HEq (modelState k (pairLabels k z) (readStates k z) (f p) (f u) (f x) h₁ h₂ h₃).1
          (starNode k p χ₀ σ₀ u x (pairLabels k (z.restrict f hf hK k) p u)
            (pairLabels k (z.restrict f hf hK k) p x)
            (stateIndex k (z.restrict f hf hK k).1 t ((z.restrict f hf hK k).2 t))) ∧
        HEq (modelState k (pairLabels k z) (readStates k z) (f p) (f u) (f x) h₁ h₂ h₃).2
          (starCovec k p χ₀ σ₀ u x (pairLabels k (z.restrict f hf hK k) p u)
            (pairLabels k (z.restrict f hf hK k) p x)
            (stateIndex k (z.restrict f hf hK k).1 t ((z.restrict f hf hK k).2 t))) := by
  set z₀ := z.restrict f hf hK k
  set g : Fin n → SimpleClass C := pairLabels k z₀ p
  set s₀ : Sym2 (Fin n) → StateIndex k C := fun _ => stateIndex k z₀.1 t (z₀.2 t)
  have hp' : p ∈ ({p, u, x} : Set (Fin n)) := by simp
  have hu' : u ∈ ({p, u, x} : Set (Fin n)) := by simp
  have hx' : x ∈ ({p, u, x} : Set (Fin n)) := by simp
  have hχ : ∀ a ∈ ({p, u, x} : Set (Fin n)), ∀ b ∈ ({p, u, x} : Set (Fin n)), a ≠ b →
      pairLabels k z (f a) (f b) = starLabels p χ₀ g a b := by
    intro a ha b hb hab
    rw [pairLabels_restrict k hf hK z hab (pair_mem_faces t (hset ▸ ha) (hset ▸ hb))]
    by_cases hap : a = p
    · rw [starLabels, if_pos hap, hap]
    · by_cases hbp : b = p
      · rw [starLabels, if_neg hap, if_pos hbp, hbp, pairLabels_comm]
      · rw [starLabels, if_neg hap, if_neg hbp]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha.resolve_left hap with rfl | rfl <;> rcases hb.resolve_left hbp with rfl | rfl
        exacts [absurd rfl hab, h₀.symm, (pairLabels_comm k _ _ _).trans h₀'.symm, absurd rfl hab]
  have hs : ∀ a b c, a < b → b < c → ({a, b, c} : Set (Fin n)) = {p, u, x} →
      readStates k z (f a) (f b) (f c) = starStates k p σ₀ s₀ a b c := by
    intro a b c hab hbc habc
    have ht := habc.trans hset.symm
    obtain ⟨rfl, rfl, rfl⟩ : a = t.1.1 ∧ b = t.1.2.1 ∧ c = t.1.2.2 := by
      rcases sorted_cases hab hbc t.2.1.ne (t.2.1.trans t.2.2.1).ne t.2.2.1.ne ht with
        h | h | h | h | h | h
      · exact h
      all_goals
        obtain ⟨rfl, rfl, rfl⟩ := h
        have := t.2.1
        have := t.2.2.1
        order
    rw [starStates_eq k p σ₀ hu hx hux hab hbc habc, readStates_restrict k hf hK z hab hbc t.2.2.2,
      readStates_triangle]
  have ho : ∀ a ∈ ({p, u, x} : Set (Fin n)), ∀ b ∈ ({p, u, x} : Set (Fin n)), a ≠ b →
      (modelEdges k (pairLabels k z)).obj (f a) (f b) =
        (modelEdges k (starLabels p χ₀ g)).obj a b := fun a ha b hb hab =>
    (modelObj_comap k hf (pairLabels k z) a b).symm.trans
      (modelObj_congr k (hχ a ha b hb hab) (hχ b hb a ha hab.symm))
  obtain ⟨hnode, hcovec⟩ := (heq_pair (ho p hp' x hx' hx) (ho u hu' x hx' hux)
    (ho p hp' u hu' hu)).1 ((modelState_comap k hf (pairLabels k z) (readStates k z) hu hx hux
      h₁ h₂ h₃).symm.trans (modelState_heq k hu hx hux hχ hs))
  exact ⟨⟨(ho p hp' u hu' hu).trans (modelObj_starLabels k p χ₀ hu g),
      (ho p hp' x hx' hx).trans (modelObj_starLabels k p χ₀ hx g),
      (ho u hu' x hx' hux).trans (modelObj_starLabels_off k p χ₀ hu hx g)⟩,
    hnode.trans (starNode_heq k p χ₀ σ₀ hu hx hux rfl rfl rfl).symm,
    hcovec.trans (starCovec_heq k p χ₀ σ₀ hu hx hux rfl rfl rfl).symm⟩

end Restrict

variable (z : LabelledState k C (layerPre K p))

/-- The lower end of a labelled layer. -/
abbrev lowState : LabelledState k C K :=
  z.restrict (lowCopy p) strictMono_bottomCopy (image_lowCopy_mem K p) k

/-- The upper end of a labelled layer. -/
abbrev highState : LabelledState k C K :=
  z.restrict (highCopy p) strictMono_topCopy (image_highCopy_mem K p) k

/-- The ends have the same labels off `p`. -/
theorem pairLabels_highState {a b : Fin n} (ha : a ≠ p) (hb : b ≠ p) (hab : a ≠ b)
    (hK : ({a, b} : Finset (Fin n)) ∈ K.faces) :
    pairLabels k (highState k z) a b = pairLabels k (lowState k z) a b := by
  rw [← pairLabels_restrict k strictMono_topCopy (image_highCopy_mem K p) z hab hK,
    ← pairLabels_restrict k strictMono_bottomCopy (image_lowCopy_mem K p) z hab hK]
  exact congrArg₂ (pairLabels k z) (highCopy_of_ne ha) (highCopy_of_ne hb)

/-- States of triangles with equal corners. -/
theorem modelState_corners_heq {m : ℕ} {χ : Fin m → Fin m → SimpleClass C}
    {s : Fin m → Fin m → Fin m → StateIndex k C} {a b c b' c' : Fin m} (hb : b = b') (hc : c = c')
    (h₁ h₂ h₃ h₁' h₂' h₃') :
    HEq (modelState k χ s a b c h₁ h₂ h₃).2 (modelState k χ s a b' c' h₁' h₂' h₃').2 := by
  subst hb hc
  rfl

open Classical in
/-- **The weight of a tetrahedron of a layer.** -/
theorem layerTetrahedron_weight {P : Set (Fin 3 → Fin n)} [Fintype (SimpleClass C)]
    (t : {t : K.OrdTriangle // t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p}) {u x : Fin n}
    (hu : p ≠ u) (hx : p ≠ x) (hux : u ≠ x)
    (hset : ({t.1.1.1, t.1.1.2.1, t.1.1.2.2} : Set (Fin n)) = {p, u, x})
    (τ : Equiv.Perm (Fin 4))
    (hτ : ![highCopy p p, lowCopy p p, lowCopy p u, lowCopy p x] ∘ τ =
      (layerTetrahedron t).toFun)
    (hsign : (layerTetrahedron t).toFun ∈ stairSigns (Finset.univ.erase p) K P ↔
      Equiv.Perm.sign τ = 1)
    (eu ex : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}) (heu : edgeEnd p eu.1 = u)
    (hex : edgeEnd p ex.1 = x) :
    (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c)
        (stairSigns (Finset.univ.erase p) K P)ᶜ (fun e => label k (z.1 e)) z.2 (layerTetrahedron t) =
      scalarTraceForm k _ (verticalProj k hx.symm (pairLabels k z (highCopy p p) (lowCopy p p))
          (pairLabels k (lowState k z) p x) (pairLabels k (highState k z) p x)
          (stateIndex k z.1 (verticalTriangle ex) (z.2 _)) ≫
        starNode k p (pairLabels k (lowState k z)) (anyStates k) u x
            (pairLabels k (lowState k z) p u) (pairLabels k (lowState k z) p x)
            (stateIndex k (lowState k z).1 t.1 ((lowState k z).2 t.1)) ▷
          ((pairLabels k z (highCopy p p) (lowCopy p p)).outᘁ : C) ≫
        (α_ _ _ _).hom ≫ (modelEdges k (pairLabels k (lowState k z))).obj u x ◁
          verticalInj k hu.symm (pairLabels k z (highCopy p p) (lowCopy p p))
            (pairLabels k (lowState k z) p u) (pairLabels k (highState k z) p u)
            (stateIndex k z.1 (verticalTriangle eu) (z.2 _)) ≫
        starCovec k p (pairLabels k (lowState k z)) (anyStates k) u x
          (pairLabels k (highState k z) p u) (pairLabels k (highState k z) p x)
          (stateIndex k (highState k z).1 t.1 ((highState k z).2 t.1))) := by
  have hw : Function.Injective ![highCopy p p, lowCopy p p, lowCopy p u, lowCopy p x] :=
    Function.Injective.of_comp_right (hτ ▸ (strictMono_toFun _).injective) τ.surjective
  rw [tetrahedronWeight_eq_weightAt_pairs k _ z _ (strictMono_toFun _) hw τ hτ hsign]
  unfold EdgeObjects.weightAt EdgeObjects.tetWeight
  simp only [Bool.false_eq_true, if_false]
  -- the edges
  have hHu : lowCopy p u = highCopy p u := (highCopy_of_ne hu.symm).symm
  have hHx : lowCopy p x = highCopy p x := (highCopy_of_ne hx.symm).symm
  have hmem : ∀ a ∈ ({p, u, x} : Set (Fin n)), a ∈ ({t.1.1.1, t.1.1.2.1, t.1.1.2.2} : Set (Fin n)) :=
    fun a ha => hset ▸ ha
  have hpu := pair_mem_faces t.1 (hmem p (by simp)) (hmem u (by simp))
  have hpx := pair_mem_faces t.1 (hmem p (by simp)) (hmem x (by simp))
  have hlu := pairLabels_restrict k strictMono_bottomCopy (image_lowCopy_mem K p) z hu hpu
  have hlx := pairLabels_restrict k strictMono_bottomCopy (image_lowCopy_mem K p) z hx hpx
  have hhu := pairLabels_restrict k strictMono_topCopy (image_highCopy_mem K p) z hu hpu
  have hhx := pairLabels_restrict k strictMono_topCopy (image_highCopy_mem K p) z hx hpx
  have hux' := pair_mem_faces t.1 (hmem u (by simp)) (hmem x (by simp))
  have hoff := pairLabels_highState k z hu.symm hx.symm hux hux'
  obtain ⟨⟨oLu, oLx, oux⟩, hα, -⟩ := restrictState_heq k strictMono_bottomCopy
    (image_lowCopy_mem K p) z (χ₀ := pairLabels k (lowState k z)) (anyStates k) t.1 hu hx hux hset
    rfl (pairLabels_comm k _ _ _) (fun h => hu (lowCopy_injective h))
    (fun h => hx (lowCopy_injective h)) (fun h => hux (lowCopy_injective h))
  obtain ⟨⟨oHu, oHx, -⟩, -, hβ⟩ := restrictState_heq k strictMono_topCopy
    (image_highCopy_mem K p) z (χ₀ := pairLabels k (lowState k z)) (anyStates k) t.1 hu hx hux hset
    hoff.symm ((pairLabels_comm k _ _ _).trans hoff.symm) (fun h => hu (highCopy_injective h))
    (fun h => hx (highCopy_injective h)) (fun h => hux (highCopy_injective h))
  refine negWeight_eq_of_heq ?_ ((congrArg _ hHu).trans oHu) oLu oux oLx
    ((congrArg _ hHx).trans oHx) hα ?_ ((modelState_corners_heq k hHu hHx _ _ _ _ _ _).trans hβ) ?_
  · exact (modelObj_of_gt k _ lowCopy_lt_highCopy).trans
      (congrArg (fun j : SimpleClass C => (j.outᘁ : C)) (pairLabels_comm k z _ _))
  · exact (verticalPair_heq k hx.symm z ex hex rfl hlx
      ((congrArg _ hHx).trans hhx) rfl _ _ _).1
  · exact (verticalPair_heq k hu.symm z eu heu rfl hlu
      ((congrArg _ hHu).trans hhu) rfl _ _ _).2

end ShortProofs.TuraevViroExtended
