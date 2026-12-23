/-
A collapse makes restriction injective on cohomology.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Matching
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Invariance

/-!
# Collapses and cohomology

A cocycle that is a coboundary on the smaller complex of an elementary collapse is one on the
larger.  So restriction to a subpolyhedron onto which a polyhedron collapses is injective on
classes in every triangulation that refines the collapsing one.

## Main results

* `SimplicialCochain.injective_map_collapse`: collapsing complexes.
* `SimplicialCochain.injective_map_of_polyhedronCollapses`: refinements of them.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex

namespace SimplicialCochain

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K L : SimplicialComplex ℝ E}
  {n : ℕ}

omit [DecidableEq E] in
/-- The empty complex has no faces. -/
theorem notMem_bot {s : Finset E} : s ∉ (⊥ : SimplicialComplex ℝ E).faces := fun h => h

/-- The inclusion of a subcomplex is a map of pairs. -/
theorem isPairMap_inclusion (hLK : L.faces ⊆ K.faces) :
    IsPairMap L (⊥ : SimplicialComplex ℝ E) K (⊥ : SimplicialComplex ℝ E) (id : E → E) :=
  ⟨fun a ha => by simpa using hLK ha, fun a ha => absurd ha notMem_bot⟩

/-- An elementary collapse makes restriction injective. -/
theorem injective_map_elementaryCollapse (h : IsElementaryCollapse K L)
    (hLK : L.faces ⊆ K.faces) :
    Function.Injective ((isPairMap_inclusion hLK).map n) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  induction c using Submodule.Quotient.induction_on with | _ φ => ?_
  rw [IsPairMap.map_mk, Submodule.Quotient.mk_eq_zero] at hc
  obtain ⟨ψ, ⟨hψa, hψ0, -⟩, hψ⟩ := hc
  obtain ⟨σ, τ, hσ, hτ, hτσ, hcard, hfree, hL⟩ := h
  obtain ⟨z, hzσ, hzτ⟩ : ∃ z ∈ σ, z ∉ τ := by
    by_contra h
    push Not at h
    have := card_le_card h
    omega
  have hστ : σ = insert z τ := (eq_of_subset_of_card_le (insert_subset hzσ hτσ)
    (by rw [card_insert_of_notMem hzτ, hcard])).symm
  set φ' : (Fin (n + 2) → E) → ℝ := fun v => φ.1 v - coboundary E n ψ v
  have hφ'a : IsAlternating φ' := fun v π => by
    simp only [φ', φ.2.1.1 v π, hψa.coboundary v π, mul_sub]
  have hψK : ψ ∈ cochains K ⊥ n := ⟨hψa,
    fun v hv => hψ0 v fun h => hv ⟨h.1, hLK h.2⟩, fun v hv => absurd hv.2 notMem_bot⟩
  have hφ'L : ∀ v, L.IsOrderedFace v → φ' v = 0 := fun v hv => by
    have := hψ v hv
    rw [show (cocycles L (⊥ : SimplicialComplex ℝ E) (n + 1)).subtype _ v =
      pullback L id (n + 1) φ.1 v from rfl, pullback_apply hv, Function.id_comp] at this
    simp [φ', this]
  have hcase : ∀ {m : ℕ} (v : Fin (m + 1) → E), K.IsOrderedFace v → ¬L.IsOrderedFace v →
      univ.image v = σ ∨ univ.image v = τ := fun v hv hv' => by
    by_contra h
    push Not at h
    exact hv' ⟨hv.1, hL.ge ⟨hv.2, by simp [h.1, h.2]⟩⟩
  let ψ' : (Fin (n + 1) → E) → ℝ := fun y =>
    if Function.Injective y ∧ univ.image y = τ then φ' (Fin.cons z y) else 0
  have hψ' : ψ' ∈ cochains K ⊥ n := ⟨(hφ'a.cons z).indicator fun y π => by
      rw [π.injective_comp, ← image_image, image_univ_of_surjective π.surjective],
    fun y hy => if_neg fun (h : Function.Injective y ∧ univ.image y = τ) => hy ⟨h.1, h.2 ▸ hτ⟩,
    fun v hv => absurd hv.2 notMem_bot⟩
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨ψ + ψ', add_mem hψK hψ', fun v hv => ?_⟩
  rw [map_add, Pi.add_apply, ← sub_eq_iff_eq_add']
  show φ' v = coboundary E n ψ' v
  have hfaceτ : ∀ i : Fin (n + 2), univ.image (v ∘ i.succAbove) = τ →
      univ.image v = σ ∧ v i = z := fun i hi => by
    have hsub : τ ⊆ univ.image v := hi ▸ by
      rw [← image_image]; exact image_subset_image (subset_univ _)
    have hcv : (univ.image v).card = n + 2 := by rw [card_image_of_injective _ hv.1]; simp
    have hcτ : τ.card = n + 1 := by
      rw [← hi, card_image_of_injective _ (hv.1.comp Fin.succAbove_right_injective)]; simp
    have hvσ : univ.image v = σ := (hfree _ hv.2 hsub).resolve_left fun e => by
      rw [e] at hcv; omega
    refine ⟨hvσ, ?_⟩
    have hmem : v i ∈ insert z τ := hστ ▸ hvσ ▸ mem_image_of_mem v (mem_univ i)
    refine (mem_insert.1 hmem).resolve_right fun hvτ => ?_
    obtain ⟨j, -, hj⟩ := mem_image.1 (hi.symm ▸ hvτ)
    exact Fin.succAbove_ne i j (hv.1 hj)
  rw [coboundary_apply]
  by_cases hvσ : univ.image v = σ
  · obtain ⟨p, -, hp⟩ := mem_image.1 (hvσ.ge hzσ)
    have himg : univ.image (v ∘ p.succAbove) = τ := by
      ext w
      have h1 : w ∈ univ.image v ↔ w = z ∨ w ∈ τ := by rw [hvσ, hστ, mem_insert]
      simp only [mem_image, mem_univ, true_and, Function.comp_apply] at h1 ⊢
      constructor
      · rintro ⟨j, rfl⟩
        exact (h1.1 ⟨_, rfl⟩).resolve_left fun e => Fin.succAbove_ne p j (hv.1 (e.trans hp.symm))
      · intro hw
        obtain ⟨i, rfl⟩ := h1.2 (Or.inr hw)
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (show i ≠ p from fun e => hzτ (hp ▸ e ▸ hw))
        exact ⟨j, rfl⟩
    rw [sum_eq_single p]
    · rw [show ψ' (v ∘ p.succAbove) = φ' (Fin.cons z (v ∘ p.succAbove)) from
        if_pos ⟨hv.1.comp Fin.succAbove_right_injective, himg⟩, hφ'a.apply_cons_succAbove, ← hp,
        Function.update_eq_self]
    · intro i _ hi
      rw [show ψ' (v ∘ i.succAbove) = 0 from if_neg fun h =>
        hi (hv.1 ((hfaceτ i h.2).2.trans hp.symm)), mul_zero]
    · simp
  · rw [sum_eq_zero fun i _ => by
      rw [show ψ' (v ∘ i.succAbove) = 0 from if_neg fun h => hvσ (hfaceτ i h.2).1, mul_zero]]
    by_cases hvL : L.IsOrderedFace v
    · exact hφ'L v hvL
    have hvτ := (hcase v hv hvL).resolve_left hvσ
    have hz : z ∉ Set.range v := fun ⟨i, hi⟩ => hzτ (hvτ ▸ hi ▸ mem_image_of_mem v (mem_univ i))
    have hzv : K.IsOrderedFace (Fin.cons z v : Fin (n + 3) → E) :=
      ⟨Fin.cons_injective_iff.2 ⟨hz, hv.1⟩, by
        convert hσ using 1
        rw [hστ, ← hvτ]
        ext w
        simp [Fin.exists_fin_succ, eq_comm]⟩
    have hd : coboundary E (n + 1) φ' (Fin.cons z v) = 0 := by
      have e : φ' = φ.1 - coboundary E n ψ := rfl
      rw [e, map_sub, Pi.sub_apply, φ.2.2 _ hzv, zero_sub, neg_eq_zero]
      exact coboundary_coboundary ψ _
    rw [coboundary_cons, sub_eq_zero] at hd
    rw [hd, coboundary_apply]
    refine sum_eq_zero fun i _ => ?_
    have hw : L.IsOrderedFace (Fin.cons z (v ∘ i.succAbove) : Fin (n + 2) → E) := by
      refine ⟨Fin.cons_injective_iff.2 ⟨fun ⟨j, hj⟩ => hz ⟨_, hj⟩,
        hv.1.comp Fin.succAbove_right_injective⟩, hL.ge ⟨K.down_closed hzv.2 (fun w hw => ?_)
          (univ_nonempty.image _), ?_⟩⟩
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hw
        refine Fin.cases ?_ (fun j => ?_) j
        · exact mem_image.2 ⟨0, by simp⟩
        · exact mem_image.2 ⟨(i.succAbove j).succ, by simp⟩
      · have hci : (univ.image (Fin.cons z (v ∘ i.succAbove) : Fin (n + 2) → E)).card = n + 2 := by
          rw [card_image_of_injective _ (Fin.cons_injective_iff.2 ⟨fun ⟨j, hj⟩ => hz ⟨_, hj⟩,
            hv.1.comp Fin.succAbove_right_injective⟩)]
          simp
        have hτc : τ.card = n + 2 := by rw [← hvτ, card_image_of_injective _ hv.1]; simp
        intro h
        rcases h with h | h
        · rw [h] at hci; omega
        · exact hzτ (h ▸ mem_image.2 ⟨0, by simp⟩)
    rw [hφ'L _ hw, mul_zero]

/-- A collapse makes restriction injective. -/
theorem injective_map_collapse (h : Relation.ReflTransGen IsElementaryCollapse K L) :
    ∀ hLK : L.faces ⊆ K.faces, Function.Injective ((isPairMap_inclusion hLK).map n) := by
  induction h with
  | refl =>
    intro hLK
    obtain ⟨_, e⟩ := IsPairMap.id_map K (⊥ : SimplicialComplex ℝ E) (n := n)
    rw [e]
    exact Function.injective_id
  | @tail M L' hKM hML ih =>
    intro hLK
    have h1 : M.faces ⊆ K.faces := HandleCalculus.faces_subset_of_reflTransGen hKM
    have h2 : L'.faces ⊆ M.faces :=
      HandleCalculus.faces_subset_of_reflTransGen (Relation.ReflTransGen.single hML)
    have e : (isPairMap_inclusion hLK).map n =
        ((isPairMap_inclusion h2).map n).comp ((isPairMap_inclusion h1).map n) :=
      IsPairMap.map_comp (isPairMap_inclusion h1) (isPairMap_inclusion h2)
    rw [e]
    exact (injective_map_elementaryCollapse hML h2).comp (ih h1)

end SimplicialCochain

namespace SimplicialCochain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K A S L : SimplicialComplex ℝ E} {n : ℕ}

/-- When the polyhedron of `K` is that of a complex `S` which `K` refines and which collapses onto
`L`, restriction to a subcomplex with the polyhedron of `L` is injective on classes. -/
theorem injective_map_of_polyhedronCollapses (hK : K.faces.Finite) (hS : S.faces.Finite)
    (hsp : K.space = S.space)
    (href : ∀ σ ∈ K.faces, ∃ s ∈ S.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E))
    (hcol : Relation.ReflTransGen IsElementaryCollapse S L) (hAK : A.faces ⊆ K.faces)
    (hA : A.space = L.space) :
    Function.Injective ((isPairMap_inclusion hAK).map n) := by
  classical
  have hLS : L.faces ⊆ S.faces := HandleCalculus.faces_subset_of_reflTransGen hcol
  have hex : ∀ v, ∃ u, v ∈ K.vertices → ∀ b ∈ S.faces, v ∈ convexHull ℝ (b : Set E) → u ∈ b :=
    fun v => by
      by_cases hv : v ∈ K.vertices
      · obtain ⟨a, ha, hva⟩ := exists_face_isInnerPoint (K := S)
          (hsp ▸ K.convexHull_subset_space hv (subset_convexHull ℝ _ (mem_coe.2 (mem_singleton_self v))))
        obtain ⟨u, hu⟩ := S.nonempty_of_mem_faces ha
        exact ⟨u, fun _ b hb hvb => hva.subset ha hb hvb hu⟩
      · exact ⟨v, fun h => absurd h hv⟩
  choose w hw using hex
  have hwa : IsApproximation K S id w := isApproximation_of_refines href hw
  have hwA : IsApproximation A L id w := hwa.restrict hAK hLS (hA ▸ Set.mapsTo_id _)
  have hid : ∀ {s : Set E}, ContinuousOn (id : E → E) s := continuousOn_id
  have hbK := bijective_map_of_isApproximation (n := n) (L := (⊥ : SimplicialComplex ℝ E))
    (L' := (⊥ : SimplicialComplex ℝ E)) hK hS (fun _ h => absurd h notMem_bot)
    (fun _ h => absurd h notMem_bot) hid hid (hsp ▸ Set.mapsTo_id _) (hsp.symm ▸ Set.mapsTo_id _)
    (fun _ _ => rfl) (fun _ _ => rfl) (Set.mapsTo_id _) (Set.mapsTo_id _) hwa
  have hbA := bijective_map_of_isApproximation (n := n) (L := (⊥ : SimplicialComplex ℝ E))
    (L' := (⊥ : SimplicialComplex ℝ E)) (hK.subset hAK) (hS.subset hLS)
    (fun _ h => absurd h notMem_bot) (fun _ h => absurd h notMem_bot) hid hid
    (hA ▸ Set.mapsTo_id _) (hA.symm ▸ Set.mapsTo_id _) (fun _ _ => rfl) (fun _ _ => rfl)
    (Set.mapsTo_id _) (Set.mapsTo_id _) hwA
  have hwK := hwa.isPairMap (L := (⊥ : SimplicialComplex ℝ E)) (L' := (⊥ : SimplicialComplex ℝ E))
    (fun _ h => absurd h notMem_bot) (fun _ h => absurd h notMem_bot) (Set.mapsTo_id _)
  have hwL := hwA.isPairMap (L := (⊥ : SimplicialComplex ℝ E)) (L' := (⊥ : SimplicialComplex ℝ E))
    (fun _ h => absurd h notMem_bot) (fun _ h => absurd h notMem_bot) (Set.mapsTo_id _)
  have e1 := IsPairMap.map_comp (n := n) hwK (isPairMap_inclusion hAK)
  have e2 := IsPairMap.map_comp (n := n) (isPairMap_inclusion hLS) hwL
  intro x y hxy
  obtain ⟨x', rfl⟩ := hbK.2 x
  obtain ⟨y', rfl⟩ := hbK.2 y
  have e3 : ((isPairMap_inclusion hAK).map n).comp (hwK.map n) =
      (hwL.map n).comp ((isPairMap_inclusion hLS).map n) := e1.symm.trans e2
  have := (LinearMap.congr_fun e3 x').symm.trans (hxy.trans (LinearMap.congr_fun e3 y'))
  exact congrArg _ (injective_map_collapse hcol hLS (hbA.1 this))

end SimplicialCochain
