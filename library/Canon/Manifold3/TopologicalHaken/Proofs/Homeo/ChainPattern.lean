/-
Patterns of faces carried to the complex of chains of faces of listed cells.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.HomeoSound
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.ChainList
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutProgram

/-!
# Patterns in the complex of chains of faces

Cells lie among the weights on labels, their corners listed by keys.  A pattern is a list of
faces given by labels.  A chain of faces of the cells runs inside a face of the pattern when the
keys of all its members use only labels of that face, so the pattern has a computed list of
chains, and the homeomorphism of the complex of chains with the union of the cells carries this
list onto the part of the pattern in the union.

## Main definitions and results

* `NormalSurfaces.Retriangulate.keyIn`, `NormalSurfaces.Retriangulate.chainPattern`, with
  `primrec_chainPattern`.
* `NormalSurfaces.Retriangulate.IsCellListing.mem_chainPattern_iff`.
-/

open Set Function NormalSurface

namespace NormalSurfaces.Retriangulate

/-- The key uses only the labels in `e`. -/
def keyIn (N : ℕ) (key e : List ℕ) : Bool :=
  allBelow N fun v => decide (e.idxOf v < e.length) || decide (key.getD (v + 1) 0 = 0)

/-- The labels of each listed chain whose faces use only the labels of a face of `Γ`. -/
def chainPattern (N : ℕ) (cells : List (List (List ℕ × List ℕ))) (Γ : List (List ℕ)) :
    List (List ℕ) :=
  (chainList cells).2.flatMap fun l => Γ.map fun e =>
    l.filter fun a => ((allFaces cells).getD (a - 1) []).all fun key => keyIn N key e

section Computability

open Primrec

/-- Whether a key uses only some labels is primitive recursive. -/
theorem primrec_keyIn {α : Type*} [Primcodable α] {N : α → ℕ} {key e : α → List ℕ}
    (hN : Primrec N) (hk : Primrec key) (he : Primrec e) :
    Primrec fun x => keyIn (N x) (key x) (e x) :=
  primrec_allBelow hN (Primrec.or.comp
    (nat_lt.comp (list_idxOf.comp snd (he.comp fst)) (list_length.comp (he.comp fst))).decide
    (Primrec.eq.comp ((list_getD 0).comp (hk.comp fst) (succ.comp snd)) (const 0)).decide).to₂

/-- The carried pattern is primitive recursive. -/
theorem primrec_chainPattern :
    Primrec fun x : (ℕ × List (List (List ℕ × List ℕ))) × List (List ℕ) =>
      chainPattern x.1.1 x.1.2 x.2 :=
  list_flatMap (snd.comp (primrec_chainList.comp (snd.comp fst)))
    (list_map (snd.comp fst) (primrec_list_filter (snd.comp fst)
      (primrec_list_all
        ((list_getD []).comp (primrec_allFaces.comp (snd.comp (fst.comp (fst.comp (fst.comp fst)))))
          (nat_sub.comp snd (const 1)))
        (primrec_keyIn (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
          snd (snd.comp (fst.comp fst))).to₂).to₂).to₂).to₂

end Computability

variable {P V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {J I : P → Type*} [∀ p, Fintype (J p)] [∀ p, DecidableEq (I p)]
  {n : ℕ} {T : ∀ p, J p → Finset (I p)} {H : ∀ p, I p → V → ℝ} {W : P → Set V}
  {v : ∀ p, J p → V} {e : P → V →ₗ[ℝ] Fin (n + 1) → ℝ} {K : Set (Fin (n + 1) → ℝ)}
  {cells : List (List (List ℕ × List ℕ))} {code : ∀ p, I p → ℕ}

/-- **A point of the union lies in a face of labels exactly when its chain does**: when all keys
of the members with positive weight use only labels of the face. -/
theorem IsCellListing.forall_mem_face_iff
    (hl : IsCellListing T v e cells (keyPoint (n + 1)) code) (h : IsCellFamily T H W v e K)
    (hsub : ∀ p, cell H W e p ⊆ stdSimplex ℝ (Fin (n + 1))) (e' : List ℕ)
    {x : Fin ((chainList cells).1 + 1) → ℝ}
    (hx : x ∈ Manifold3.tetrahedraSpace (chainList cells)) :
    (∀ u : Fin (n + 1), chainPoint (labelFace cells (keyPoint (n + 1))) x u ≠ 0 → (u : ℕ) ∈ e') ↔
      ∀ a, x a ≠ 0 → ((allFaces cells).getD ((a : ℕ) - 1) []).all
        (fun key => keyIn (n + 1) key e') = true := by
  classical
  set f := labelFace cells (keyPoint (n + 1))
  obtain ⟨hxs, l, hl', hsupp⟩ := (Haken.mem_tetrahedraSpace_list (L := (chainList cells).2)).1 hx
  have hlist := hl.isTetrahedronList_chainList h l hl'
  have hne : ∀ a, x a ≠ 0 → (a : ℕ) ≠ 0 := fun a ha =>
    Nat.one_le_iff_ne_zero.1 (hlist.2.2 a (hsupp a ha)).1
  have hlab : ∀ a : Fin ((chainList cells).1 + 1), (a : ℕ) ≠ 0 →
      f a = ((allFaces cells).getD ((a : ℕ) - 1) []).toFinset.image (keyPoint (n + 1)) :=
    fun a ha => if_neg ha
  -- the keys of a chain are points with nonnegative weights that are not all zero
  have hpoint : ∀ a, x a ≠ 0 → ∀ w ∈ f a, w ∈ stdSimplex ℝ (Fin (n + 1)) := fun a ha w hw => by
    obtain ⟨p, S, -, hS⟩ := hl.labelFace_spec.2 a (hne a ha)
    exact hsub p (h.mem_of_mem_faceSet (S := S) (hS ▸ hw)).2
  have hkey : ∀ a : Fin ((chainList cells).1 + 1), x a ≠ 0 →
      ((∀ w ∈ f a, ∀ u : Fin (n + 1), (u : ℕ) ∉ e' → w u = 0) ↔
        (((allFaces cells).getD ((a : ℕ) - 1) []).all fun key => keyIn (n + 1) key e') = true) := by
    intro a ha
    simp only [hlab a (hne a ha), Finset.forall_mem_image, List.mem_toFinset, List.all_eq_true,
      keyIn, allBelow_iff, Bool.or_eq_true, decide_eq_true_iff, List.idxOf_lt_length_iff]
    refine forall₂_congr fun key hkey => ⟨fun hz u hu => ?_, fun hz u hu => ?_⟩
    · refine or_iff_not_imp_left.2 fun hue => ?_
      have hw := hpoint a ha (keyPoint (n + 1) key) (by
        rw [hlab a (hne a ha)]
        exact Finset.mem_image_of_mem _ (List.mem_toFinset.2 hkey))
      have hhead : (key.headI : ℝ) ≠ 0 := fun h0 => by
        simpa [keyPoint, h0] using hw.2
      simpa [keyPoint, hhead] using hz ⟨u, hu⟩ hue
    · rw [keyPoint, (hz u u.isLt).resolve_left hu, Nat.cast_zero, zero_div]
  -- the point of the union lies in a face exactly when the members of the chain do
  have hzero : ∀ u : Fin (n + 1),
      chainPoint f x u = 0 ↔ ∀ a, x a ≠ 0 → ∀ w ∈ f a, w u = 0 := by
    intro u
    simp only [chainPoint, centreOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ => ?_]
    · refine ⟨fun hz a ha w hw => ?_, fun hz a _ => ?_⟩
      · have hsum := (mul_eq_zero.1 (hz a (Finset.mem_univ a))).resolve_left ha
        have hnn : ∀ w' ∈ f a, 0 ≤ ((f a).card : ℝ)⁻¹ * w' u := fun w' hw' =>
          mul_nonneg (by positivity) ((hpoint a ha w' hw').1 u)
        refine (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum w hw)).resolve_left ?_
        exact inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hw))
      · by_cases ha : x a = 0
        · simp [ha]
        · rw [Finset.sum_eq_zero fun w hw => by rw [hz a ha w hw, mul_zero], mul_zero]
    · by_cases ha : x a = 0
      · simp [ha]
      · exact mul_nonneg (hxs.1 a) (Finset.sum_nonneg fun w hw =>
          mul_nonneg (by positivity) ((hpoint a ha w hw).1 u))
  refine ⟨fun hfe a ha => (hkey a ha).1 fun w hw u hu =>
    (hzero u).1 (not_imp_comm.1 (hfe u) hu) a ha w hw, fun hall u hu => by_contra fun hue => ?_⟩
  exact hu ((hzero u).2 fun a ha w hw => (hkey a ha).2 (hall a ha) w hw u hue)

/-- **The carried pattern is the pattern in the union of the cells.**  The point of the union
with weights `x` on the chains lies in a face of the pattern exactly when `x` lies in the carried
pattern. -/
theorem IsCellListing.mem_chainPattern_iff
    (hl : IsCellListing T v e cells (keyPoint (n + 1)) code) (h : IsCellFamily T H W v e K)
    (hsub : ∀ p, cell H W e p ⊆ stdSimplex ℝ (Fin (n + 1))) (Γ : List (List ℕ))
    {x : Fin ((chainList cells).1 + 1) → ℝ}
    (hx : x ∈ Manifold3.tetrahedraSpace (chainList cells))
    (hφ : chainPoint (labelFace cells (keyPoint (n + 1))) x ∈ stdSimplex ℝ (Fin (n + 1))) :
    chainPoint (labelFace cells (keyPoint (n + 1))) x ∈ Manifold3.tetrahedraSpace (n, Γ) ↔
      x ∈ Manifold3.tetrahedraSpace ((chainList cells).1, chainPattern (n + 1) cells Γ) := by
  have hxs := ((Haken.mem_tetrahedraSpace_list (L := (chainList cells).2)).1 hx).1
  obtain ⟨l, hl', hsupp⟩ := ((Haken.mem_tetrahedraSpace_list (L := (chainList cells).2)).1 hx).2
  simp only [Haken.mem_tetrahedraSpace_list, hφ, true_and, chainPattern, List.mem_flatMap,
    List.mem_map]
  refine Iff.trans ?_ (and_iff_right hxs).symm
  constructor
  · rintro ⟨e', he', hfe⟩
    exact ⟨_, ⟨l, hl', e', he', rfl⟩, fun a ha => List.mem_filter.2
      ⟨hsupp a ha, (hl.forall_mem_face_iff h hsub e' hx).1 hfe a ha⟩⟩
  · rintro ⟨_, ⟨l', -, e', he', rfl⟩, hall⟩
    exact ⟨e', he', (hl.forall_mem_face_iff h hsub e' hx).2 fun a ha =>
      (List.mem_filter.1 (hall a ha)).2⟩

end NormalSurfaces.Retriangulate
