/-
The free legs of the network of tetrahedra of a relative complex.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.GluedBoundary
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.VertexLink
import Canon.Lemmas.SimplicialComplex.OrientedFaces
import Canon.Lemmas.TuraevViro.Extended.Composition.Embedding

/-!
# The slots of a relative complex

A triangle of an end lies in one tetrahedron, any other triangle in two with opposite signs.  So
the tetrahedra, with the triangles of the ends as free legs, take one vector and one covector from
every triangle.

## Main definitions

* `endTriangle`: the triangles of the ends.
* `IsVectorEnd`: the legs that give a vector.

## Main results

* `existsUnique_vectorSlot_or_end`, `existsUnique_covectorSlot_or_end`: the network is closed.
-/

noncomputable section

open Function PreAbstractSimplicialComplex TuraevViro TensorNetwork

namespace ShortProofs.TuraevViroExtended

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {L : PreAbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)} (W : RelativeComplex S S' L Q)

/-- The triangles of the two ends in the complex. -/
abbrev endTriangle : K.OrdTriangle ⊕ K'.OrdTriangle → L.OrdTriangle :=
  Sum.elim (RelativeComplex.mapTriangle W.source W.source_strictMono W.image_source_mem)
    (RelativeComplex.mapTriangle W.target W.target_strictMono W.image_target_mem)

variable (K K' P P') in
/-- The legs that give a vector: positive triangles of the source, negative ones of the target. -/
def IsVectorEnd : K.OrdTriangle ⊕ K'.OrdTriangle → Prop :=
  Sum.elim (fun t => ![t.1.1, t.1.2.1, t.1.2.2] ∈ P) fun t => ![t.1.1, t.1.2.1, t.1.2.2] ∉ P'

/-- Different legs are different triangles. -/
theorem injective_endTriangle : Injective (endTriangle W) := by
  refine (RelativeComplex.mapTriangle_injective _ _ _).sumElim
    (RelativeComplex.mapTriangle_injective _ _ _) fun a b e => ?_
  refine image_source_ne_image_target (W := W) a.2.2.2 a.card_verts b.2.2.2 ?_
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, Finset.image_insert,
    Finset.image_insert, Finset.image_singleton]
  exact congrArg OrdTriangle.verts e

open Classical in
/-- A triangle of an end lies in one tetrahedron, on the side the surface says. -/
theorem existsUnique_opposite_end (a : K.OrdTriangle ⊕ K'.OrdTriangle) :
    ∃ w, (w ∉ (endTriangle W a).verts ∧ insert w (endTriangle W a).verts ∈ L.faces) ∧
      (coneTuple w (endTriangle W a) ∈ Q ↔ ¬IsVectorEnd K P K' P' a) ∧
      ∀ w', w' ∉ (endTriangle W a).verts → insert w' (endTriangle W a).verts ∈ L.faces →
        w' = w := by
  set t := endTriangle W a with ht
  have hb : (∃ b ∈ K.faces, b.image W.source = t.verts) ∨
      ∃ b ∈ K'.faces, b.image W.target = t.verts := by
    rcases a with b | b
    · exact Or.inl ⟨b.verts, b.2.2.2, by simp [ht, OrdTriangle.verts, RelativeComplex.mapTriangle]⟩
    · exact Or.inr ⟨b.verts, b.2.2.2, by simp [ht, OrdTriangle.verts, RelativeComplex.mapTriangle]⟩
  obtain ⟨-, c, ⟨hc, htc, hcc⟩, huniq⟩ :=
    (boundary_triangle_iff t.card_verts).1 ((W.boundary_faces _).2 hb)
  obtain ⟨w, hw, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨htc, by rw [t.card_verts, hcc]⟩
  refine ⟨w, ⟨hw, hc⟩, ?_, fun w' hw' hf => eq_of_insert_eq_insert hw'
    (huniq _ ⟨hf, Finset.subset_insert _ _, by rw [Finset.card_insert_of_notMem hw', t.card_verts]⟩)⟩
  have hperm : ∀ {x y z : Fin m}, Injective ![x, y, z, w] →
      Finset.univ.image ![x, y, z, w] ∈ L.faces → (![w, x, y, z] ∈ Q ↔ ![x, y, z, w] ∉ Q) := by
    intro x y z hi hf
    have h := W.isOrientation.2.1 _ hi hf (finRotate 4)⁻¹
    rw [show Equiv.Perm.sign (finRotate 4)⁻¹ = -1 by decide] at h
    have he : (![x, y, z, w] ∘ ⇑(finRotate 4)⁻¹) = ![w, x, y, z] := by
      funext j
      fin_cases j <;> rfl
    rw [he] at h
    simpa using h
  have hinj : Injective ![t.1.1, t.1.2.1, t.1.2.2, w] := by
    have h1 : Injective ![w, t.1.1, t.1.2.1, t.1.2.2] := coneTuple_injective hw
    have h2 : ![t.1.1, t.1.2.1, t.1.2.2, w] =
        ![w, t.1.1, t.1.2.1, t.1.2.2] ∘ ⇑(finRotate 4) := by
      funext j
      fin_cases j <;> rfl
    rw [h2]
    exact h1.comp (finRotate 4).injective
  have himg : Finset.univ.image ![t.1.1, t.1.2.1, t.1.2.2, w] ∈ L.faces := by
    convert hc using 1
    ext x
    simp [OrdTriangle.verts, Fin.exists_fin_succ, eq_comm]
    tauto
  rw [show coneTuple w t = ![w, t.1.1, t.1.2.1, t.1.2.2] from rfl, hperm hinj himg]
  have hrange : w ∉ Set.range ![t.1.1, t.1.2.1, t.1.2.2] := by
    rintro ⟨j, rfl⟩
    fin_cases j <;> simp [OrdTriangle.verts] at hw
  rcases a with b | b
  · refine not_congr (W.source_orientation ![b.1.1, b.1.2.1, b.1.2.2] w ?_ ?_ ?_ himg)
    · exact Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i <;> [exact b.2.1; exact b.2.2.1]
    · convert b.2.2.2 using 1
      ext x
      simp [Fin.exists_fin_succ, eq_comm]
    · convert hrange using 3
      funext j
      fin_cases j <;> rfl
  · refine (not_congr (W.target_orientation ![b.1.1, b.1.2.1, b.1.2.2] w ?_ ?_ ?_ himg)).trans
      Iff.rfl
    · exact Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i <;> [exact b.2.1; exact b.2.2.1]
    · convert b.2.2.2 using 1
      ext x
      simp [Fin.exists_fin_succ, eq_comm]
    · convert hrange using 3
      funext j
      fin_cases j <;> rfl

include W in
open Classical in
/-- A triangle of no end lies in two tetrahedra. -/
theorem exists_two_opposite (t : L.OrdTriangle) (ht : ∀ a, endTriangle W a ≠ t) :
    ∃ w w', w ≠ w' ∧ (w ∉ t.verts ∧ insert w t.verts ∈ L.faces) ∧
      (w' ∉ t.verts ∧ insert w' t.verts ∈ L.faces) := by
  obtain ⟨c, hc, htc, hcc⟩ := exists_tetrahedron W.isManifold t.verts_mem
  have hnot : ¬∃! c, c ∈ L.faces ∧ t.verts ⊆ c ∧ c.card = 4 := fun h => by
    rcases (W.boundary_faces t.verts).1 ((boundary_triangle_iff t.card_verts).2 ⟨t.verts_mem, h⟩)
      with ⟨b, hb, hbe⟩ | ⟨b, hb, hbe⟩
    · obtain ⟨x, hx⟩ := RelativeComplex.exists_mapTriangle_eq W.source W.source_strictMono
        W.image_source_mem t hb hbe
      exact ht (Sum.inl x) hx
    · obtain ⟨x, hx⟩ := RelativeComplex.exists_mapTriangle_eq W.target W.target_strictMono
        W.image_target_mem t hb hbe
      exact ht (Sum.inr x) hx
  obtain ⟨c', ⟨hc', htc', hcc'⟩, hne⟩ : ∃ c', (c' ∈ L.faces ∧ t.verts ⊆ c' ∧ c'.card = 4) ∧
      c' ≠ c := by
    by_contra! h
    exact hnot ⟨c, ⟨hc, htc, hcc⟩, h⟩
  obtain ⟨w, hw, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨htc, by rw [t.card_verts, hcc]⟩
  obtain ⟨w', hw', rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨htc', by rw [t.card_verts, hcc']⟩
  exact ⟨w, w', fun e => hne (by rw [e]), ⟨hw, hc⟩, hw', hc'⟩

include W in
open Classical in
/-- A condition that holds on one side of every triangle singles out one slot or one leg. -/
theorem existsUnique_slot_or_end (R : L.OrdTetrahedron → L.OrdTriangle → Prop)
    (c : Fin m → L.OrdTriangle → Prop) (leg : K.OrdTriangle ⊕ K'.OrdTriangle → Prop)
    (hR : ∀ σ t, R σ t → IsFaceOf t σ)
    (hRc : ∀ σ t, IsFaceOf t σ →
      ∃ w, w ∉ t.verts ∧ σ.verts = insert w t.verts ∧ (R σ t ↔ c w t))
    (hc : ∀ (t : L.OrdTriangle) a b, a ≠ b → a ∉ t.verts → insert a t.verts ∈ L.faces →
      b ∉ t.verts → insert b t.verts ∈ L.faces → (c a t ↔ ¬c b t))
    (hleg : ∀ a w, w ∉ (endTriangle W a).verts → insert w (endTriangle W a).verts ∈ L.faces →
      (c w (endTriangle W a) ↔ ¬leg a))
    (t : L.OrdTriangle) :
    ∃! n : L.OrdTetrahedron ⊕ (K.OrdTriangle ⊕ K'.OrdTriangle),
      Sum.elim (fun σ => R σ t) (fun a => endTriangle W a = t ∧ leg a) n := by
  have hslot : ∀ w, w ∉ t.verts → insert w t.verts ∈ L.faces → c w t →
      (∀ w', w' ∉ t.verts → insert w' t.verts ∈ L.faces → c w' t → w' = w) →
      ∃ σ, R σ t ∧ ∀ σ', R σ' t → σ' = σ := fun w hw hf hcw huniq => by
    obtain ⟨σ, hσv, hσf⟩ := exists_tetrahedron_of_insert t hw hf
    obtain ⟨w₀, hw₀, hv₀, hiff⟩ := hRc σ t hσf
    obtain rfl : w₀ = w := eq_of_insert_eq_insert hw₀ (hv₀.symm.trans hσv)
    refine ⟨σ, hiff.2 hcw, fun σ' hσ' => ?_⟩
    obtain ⟨w', hw', hv', hiff'⟩ := hRc σ' t (hR σ' t hσ')
    obtain rfl := huniq w' hw' (hv' ▸ σ'.verts_mem) (hiff'.1 hσ')
    exact OrdTetrahedron.verts_injective (hv'.trans hσv.symm)
  by_cases ht : ∃ a, endTriangle W a = t
  · obtain ⟨a, rfl⟩ := ht
    obtain ⟨w, ⟨hw, hf⟩, -, huniq⟩ := existsUnique_opposite_end W a
    by_cases ha : leg a
    · refine ⟨Sum.inr a, ⟨rfl, ha⟩, ?_⟩
      rintro (σ | a') hn
      · obtain ⟨w', hw', hv', hiff⟩ := hRc σ _ (hR σ _ hn)
        exact absurd ha ((hleg a w' hw' (hv' ▸ σ.verts_mem)).1 (hiff.1 hn))
      · exact congrArg Sum.inr (injective_endTriangle W hn.1)
    · obtain ⟨σ, hσ, hσu⟩ := hslot w hw hf ((hleg a w hw hf).2 ha)
        fun w' hw' hf' _ => huniq w' hw' hf'
      refine ⟨Sum.inl σ, hσ, ?_⟩
      rintro (σ' | a') hn
      · exact congrArg Sum.inl (hσu σ' hn)
      · exact absurd hn.2 (injective_endTriangle W hn.1 ▸ ha)
  · push Not at ht
    obtain ⟨w₁, w₂, hne, h₁, h₂⟩ := exists_two_opposite W t ht
    obtain ⟨w, hw, hcw⟩ : ∃ w, (w ∉ t.verts ∧ insert w t.verts ∈ L.faces) ∧ c w t := by
      by_cases h : c w₁ t
      · exact ⟨w₁, h₁, h⟩
      · exact ⟨w₂, h₂, by_contra fun h' => h ((hc t w₁ w₂ hne h₁.1 h₁.2 h₂.1 h₂.2).2 h')⟩
    obtain ⟨σ, hσ, hσu⟩ := hslot w hw.1 hw.2 hcw fun w' hw' hf' hcw' => by
      by_contra he
      exact (hc t w' w he hw' hf' hw.1 hw.2).1 hcw' hcw
    refine ⟨Sum.inl σ, hσ, ?_⟩
    rintro (σ' | a') hn
    · exact congrArg Sum.inl (hσu σ' hn)
    · exact absurd hn.1 (ht a')

/-- An increasing ordering outside an orientation is one of the opposite orientation. -/
theorem mem_compl_orientation_iff (σ : L.OrdTetrahedron) :
    σ.toFun ∈ Qᶜ ↔
      σ.toFun ∈ {u | Injective u ∧ Finset.univ.image u ∈ L.faces ∧ u ∉ Q} :=
  ⟨fun h => ⟨σ.toFun_injective, by rw [σ.image_toFun]; exact σ.verts_mem, h⟩, fun h => h.2.2⟩

include W in
open Classical in
/-- The sides of the slots of the network, by the opposite vertex. -/
theorem exists_opposite_slot (σ : L.OrdTetrahedron) (t : L.OrdTriangle) (ht : IsFaceOf t σ) :
    ∃ w, w ∉ t.verts ∧ σ.verts = insert w t.verts ∧
      (IsVectorSlot (fun σ : L.OrdTetrahedron => σ.toFun ∈ Qᶜ) OrdTetrahedron.face0
        OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 σ t ↔
          coneTuple w t ∈ Q) ∧
      (IsCovectorSlot (fun σ : L.OrdTetrahedron => σ.toFun ∈ Qᶜ) OrdTetrahedron.face0
        OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 σ t ↔
          coneTuple w t ∉ Q) := by
  obtain ⟨w, hw, hv, h₁, h₂⟩ := exists_opposite_vertex W.isOrientation.opposite σ t ht
  have hcone : coneTuple w t ∈ {u | Injective u ∧ Finset.univ.image u ∈ L.faces ∧ u ∉ Q} ↔
      coneTuple w t ∉ Q :=
    ⟨fun h => h.2.2, fun h => ⟨coneTuple_injective hw, by
      rw [image_coneTuple]; exact hv ▸ σ.verts_mem, h⟩⟩
  refine ⟨w, hw, hv, ?_, ?_⟩
  · refine Iff.trans ?_ (h₁.trans ((not_congr hcone).trans not_not))
    simp only [IsVectorSlot, mem_compl_orientation_iff]
    split_ifs <;> exact Iff.rfl
  · refine Iff.trans ?_ (h₂.trans hcone)
    simp only [IsCovectorSlot, mem_compl_orientation_iff]
    split_ifs <;> exact Iff.rfl

open Classical in
/-- **Every triangle gives a vector to one tetrahedron or leg.** -/
theorem existsUnique_vectorSlot_or_end (t : L.OrdTriangle) :
    ∃! n : L.OrdTetrahedron ⊕ (K.OrdTriangle ⊕ K'.OrdTriangle), Sum.elim
      (fun σ => IsVectorSlot (fun σ : L.OrdTetrahedron => σ.toFun ∈ Qᶜ) OrdTetrahedron.face0
        OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 σ t)
      (fun a => endTriangle W a = t ∧ IsVectorEnd K P K' P' a) n := by
  refine existsUnique_slot_or_end W _ (fun w t => coneTuple w t ∈ Q) _ (fun σ t h => ?_)
    (fun σ t h => ?_) (fun t a b hab ha hfa hb hfb =>
      coneTuple_mem_iff_not W.isOrientation t hab ha hfa hb hfb) (fun a w hw hf => ?_) t
  · unfold IsVectorSlot at h
    unfold IsFaceOf
    split_ifs at h <;> tauto
  · obtain ⟨w, hw, hv, h₁, -⟩ := exists_opposite_slot W σ t h
    exact ⟨w, hw, hv, h₁⟩
  · obtain ⟨w₀, -, hiff, huniq⟩ := existsUnique_opposite_end W a
    rw [huniq w hw hf]
    exact hiff

open Classical in
/-- **Every triangle gives a covector to one tetrahedron or leg.** -/
theorem existsUnique_covectorSlot_or_end (t : L.OrdTriangle) :
    ∃! n : L.OrdTetrahedron ⊕ (K.OrdTriangle ⊕ K'.OrdTriangle), Sum.elim
      (fun σ => IsCovectorSlot (fun σ : L.OrdTetrahedron => σ.toFun ∈ Qᶜ) OrdTetrahedron.face0
        OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 σ t)
      (fun a => endTriangle W a = t ∧ ¬IsVectorEnd K P K' P' a) n := by
  refine existsUnique_slot_or_end W _ (fun w t => coneTuple w t ∉ Q) _ (fun σ t h => ?_)
    (fun σ t h => ?_) (fun t a b hab ha hfa hb hfb =>
      not_congr (coneTuple_mem_iff_not W.isOrientation t hab ha hfa hb hfb)) (fun a w hw hf => ?_) t
  · unfold IsCovectorSlot at h
    unfold IsFaceOf
    split_ifs at h <;> tauto
  · obtain ⟨w, hw, hv, -, h₂⟩ := exists_opposite_slot W σ t h
    exact ⟨w, hw, hv, h₂⟩
  · obtain ⟨w₀, -, hiff, huniq⟩ := existsUnique_opposite_end W a
    rw [huniq w hw hf]
    exact not_congr hiff

end ShortProofs.TuraevViroExtended
