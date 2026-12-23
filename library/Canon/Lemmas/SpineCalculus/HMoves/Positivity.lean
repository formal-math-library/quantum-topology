/-
Positive numberings before and after the steps between H-triangulations.
-/
import Canon.SpineCalculus.HMoves
import Canon.Lemmas.SpineCalculus.IsotopyOrientation
import Canon.Lemmas.SpineCalculus.QuasiRegular.OrientedGluing
import Canon.Lemmas.SpineCalculus.QuasiRegular.OuterSides

/-!
# Positive numberings along H-moves

A deformation from the identity through injective maps keeps the local degree, so the tetrahedra
that an isotopy or a crushing carries onto each other have positive numberings of one parity,
corrected by the renumbering. In a 2–3 move each outer side of the bipyramid is glued to a kept
tetrahedron, the poles being distinct points, so the old and the new tetrahedra of the bipyramid
all have positive numberings of one parity: the new ones are oriented coherently with the old.

## Main results

* `SpineCalculus.sign_numbering_of_deformation`: a deformation keeps the parity.
* `SpineCalculus.sign_numbering_of_isIsotopic`: the parity after an isotopy.
* `SpineCalculus.CrushesTo.sign_numbering_keep`: the parity after a crushing.
* `SpineCalculus.TwoThreeHMove.sign_numbering_keep`,
  `SpineCalculus.TwoThreeHMove.sign_numbering_bipyramid`: the parities of a 2–3 move.
* `SpineCalculus.TwoThreeHMove.exists_adapted_numbering`: a numbering adapted to a 2–3 move.
-/

open TuraevViro TuraevViro.GluedTetrahedra Set Filter Topology
open Equiv (Perm)
open scoped Manifold unitInterval

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

section Signs

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {T T' : GluedTetrahedra M}
  {π : T.Tet → Perm (Fin 4)} {π' : T'.Tet → Perm (Fin 4)}

/-- A deformation from the identity through injective maps that carries the tetrahedron `t'` of
`T'` onto the tetrahedron `t` of `T`, with the vertex `a` at `ρ a`, makes the parity of a positive
numbering of `t'` that of `t` times that of `ρ`. -/
theorem sign_numbering_of_deformation (hT : T.IsQuasiRegular) (hT' : T'.IsQuasiRegular)
    (hπ : T.IsPositiveNumbering o π) (hπ' : T'.IsPositiveNumbering o π') (F : C(I × M, M))
    (hF0 : ∀ x, F (0, x) = x) (hinj : ∀ r : I, r < 1 → Function.Injective fun x => F (r, x))
    {t : T.Tet} {t' : T'.Tet} (ρ : Perm (Fin 4))
    (hmap : ∀ (p : TuraevViro.truncatedTetrahedron (T.ideal t))
        (p' : TuraevViro.truncatedTetrahedron (T'.ideal t')),
      (∀ a, (p' : Fin 4 → ℝ) (ρ a) = (p : Fin 4 → ℝ) a) →
        F (1, T'.tetrahedronMap t' p') = T.tetrahedronMap t p) :
    Perm.sign (π' t') = Perm.sign ρ * Perm.sign (π t) := by
  set U : Set (EuclideanSpace ℝ (Fin 3)) := {y | ∀ l, 0 < positionCoords y l}
  have hU : IsOpen U := isOpen_openSimplex
  have hUs : U ⊆ {y | ∀ l, 0 ≤ positionCoords y l} := fun y hy l => (hy l).le
  let g : I → EuclideanSpace ℝ (Fin 3) → M := fun r y => F (r, tetPoint hT' t' (ρ * π t) y)
  have h1 : ∀ y ∈ U, g 1 y = tetPoint hT t (π t) y := fun y hy => by
    simp only [g]
    rw [tetPoint_eq hT t (hUs hy), tetPoint_eq hT' t' (hUs hy)]
    refine hmap _ _ fun a => ?_
    change positionCoords y ((ρ * π t).symm (ρ a)) = positionCoords y ((π t).symm a)
    simp [Equiv.Perm.mul_def]
  have hg : ContinuousOn (fun q : I × EuclideanSpace ℝ (Fin 3) => g q.1 q.2) (univ ×ˢ U) :=
    F.continuous.comp_continuousOn (continuousOn_fst.prodMk
      (((continuousOn_tetPoint hT' t' _).mono hUs).comp continuousOn_snd fun q hq => hq.2))
  have hi : ∀ r, InjOn (g r) U := fun r => by
    by_cases hr : r < 1
    · exact fun a ha b hb hab => injOn_tetPoint hT' t' _ (hUs ha) (hUs hb) (hinj r hr hab)
    · obtain rfl : r = 1 := le_antisymm r.2.2 (not_lt.1 hr)
      intro a ha b hb hab
      rw [h1 a ha, h1 b hb] at hab
      exact injOn_tetPoint hT t _ (hUs ha) (hUs hb) hab
  have hs : o.HasLocalSign (g 1) barycentre 1 := by
    refine ((isPositiveNumbering_iff hT).1 hπ t).congr ?_
    filter_upwards [hU.mem_nhds barycentre_mem] with y hy using (h1 y hy).symm
  have h0 : o.HasLocalSign (tetPoint hT' t' (ρ * π t)) barycentre 1 :=
    (hasLocalSign_of_family (by norm_num) hU hg hi barycentre_mem hs 0).congr
      (Eventually.of_forall fun y => hF0 _)
  have h' := hasLocalSign_renumber hT' ((isPositiveNumbering_iff hT').1 hπ' t')
    ((π' t').symm * (ρ * π t))
  rw [show π' t' * ((π' t').symm * (ρ * π t)) = ρ * π t by
    ext x; simp [Equiv.Perm.mul_def], mul_one] at h'
  have h : Perm.sign ((π' t').symm * (ρ * π t)) = 1 := Units.ext (h'.unique hU
    ((continuousOn_tetPoint hT' t' _).mono hUs) ((injOn_tetPoint hT' t' _).mono hUs)
    barycentre_mem h0)
  rw [map_mul, map_mul, Equiv.Perm.sign_symm] at h
  calc Perm.sign (π' t') = Perm.sign (π' t') * (Perm.sign (π' t') *
        (Perm.sign ρ * Perm.sign (π t))) := by rw [h, mul_one]
    _ = Perm.sign ρ * Perm.sign (π t) := by rw [← mul_assoc, Int.units_mul_self, one_mul]

/-- After a crushing the kept tetrahedra have positive numberings of the old parities. -/
theorem CrushesTo.sign_numbering_keep {keep : T.Tet → T'.Tet} (h : CrushesTo T' T keep)
    (hT : T.IsQuasiRegular) (hT' : T'.IsQuasiRegular) (hπ : T.IsPositiveNumbering o π)
    (hπ' : T'.IsPositiveNumbering o π') (t : T.Tet) :
    Perm.sign (π' (keep t)) = Perm.sign (π t) := by
  obtain ⟨F, hF0, hF, hmap⟩ := h
  simpa using sign_numbering_of_deformation hT hT' hπ hπ' F hF0
    (fun r hr => (hF r hr).injective) 1 fun p p' hp => hmap t p p' (funext hp)

end Signs

variable {L L' : Set M} {H : HTriangulation M L} {H' : HTriangulation M L'}

section Isotopy

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- After an isotopy the parities of positive numberings are changed by the renumbering alone. -/
theorem sign_numbering_of_isIsotopic {h : I → M ≃ₜ M} (hh : Continuous fun p : I × M => h p.1 p.2)
    (h0 : h 0 = Homeomorph.refl M) {e : H.tri.Tet → H'.tri.Tet} {ρ : H.tri.Tet → Perm (Fin 4)}
    (hmap : ∀ (t : H.tri.Tet) (p : TuraevViro.truncatedTetrahedron (H.tri.ideal t))
        (p' : TuraevViro.truncatedTetrahedron (H'.tri.ideal (e t))),
      (∀ a, (p' : Fin 4 → ℝ) (ρ t a) = (p : Fin 4 → ℝ) a) →
        h 1 (H.tri.tetrahedronMap t p) = H'.tri.tetrahedronMap (e t) p')
    {π : H.tri.Tet → Perm (Fin 4)} {π' : H'.tri.Tet → Perm (Fin 4)}
    (hπ : H.tri.IsPositiveNumbering o π) (hπ' : H'.tri.IsPositiveNumbering o π')
    (t : H.tri.Tet) : Perm.sign (π' (e t)) = Perm.sign (ρ t) * Perm.sign (π t) := by
  have := sign_numbering_of_deformation H'.quasiRegular H.quasiRegular hπ' hπ ⟨_, hh⟩
    (fun x => (DFunLike.congr_fun h0 x :)) (fun r _ => (h r).injective) (t := e t) (t' := t)
    (ρ t).symm fun p p' hp => hmap t p' p fun a => by rw [← hp, Equiv.symm_apply_apply]
  rw [this, Equiv.Perm.sign_symm, ← mul_assoc, Int.units_mul_self, one_mul]

end Isotopy

namespace TwoThreeHMove

variable (m : TwoThreeHMove H H')

/-- The corners on the outer sides are the same points before and after the move. -/
theorem cornerPoint_outer {x : H.tri.Tet × Fin 4} {x' : H'.tri.Tet × Fin 4} {φ : Perm (Fin 4)}
    (hx : SidesCorrespond m.oldTet m.newTet m.keep m.oldOrder m.newOrder x x' φ) {v : Fin 4}
    (hv : v ≠ x.2) :
    cornerPoint H'.quasiRegular x'.1 (φ v) = cornerPoint H.quasiRegular x.1 v :=
  m.map_outer x x' φ hx _ _ (Pi.single_eq_of_ne hv.symm _) fun a => by
    change (Pi.single (φ v) 1 : Fin 4 → ℝ) (φ a) = (Pi.single v 1 : Fin 4 → ℝ) a
    simp [Pi.single_apply]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Perm (Fin 4)}
  {π' : H'.tri.Tet → Perm (Fin 4)}

/-- A 2–3 move keeps the parities of the positive numberings of the other tetrahedra. -/
theorem sign_numbering_keep (hπ : H.tri.IsPositiveNumbering o π)
    (hπ' : H'.tri.IsPositiveNumbering o π') (t : {t : H.tri.Tet // t ∉ Set.range m.oldTet}) :
    Perm.sign (π' (m.keep t)) = Perm.sign (π t) := by
  simpa using sign_numbering_of_deformation H.quasiRegular H'.quasiRegular hπ hπ'
    ⟨fun q : I × M => q.2, continuous_snd⟩ (fun _ => rfl) (fun _ _ => Function.injective_id)
    (t := t.1) (t' := (m.keep t).1) 1 fun p p' hp => m.map_keep t p p' (funext hp)

/-- The new tetrahedra of a 2–3 move are oriented coherently with the old ones: all five have
positive numberings of one parity. -/
theorem sign_numbering_bipyramid (hπ : H.tri.IsPositiveNumbering o π)
    (hπ' : H'.tri.IsPositiveNumbering o π') (j : Fin 2) (k : Fin 3) :
    Perm.sign (π' (m.newTet k)) = Perm.sign (π (m.oldTet j)) := by
  obtain ⟨a, φ, hφ, ha, hx, -⟩ := exists_outerSide m.toTwoThreeMove j k
  set y := H.tri.neighbourSide (m.oldTet j) a
  have hy := outerNeighbour_notMem_range m.toTwoThreeMove H.quasiRegular H'.quasiRegular ha
  obtain ⟨hn, hg⟩ := m.glue_outer _ _ _ hx ((m.keep ⟨y.1, hy⟩).1, y.2) 1 (Or.inl ⟨hy, rfl, rfl⟩)
  rw [neighbourSide_eq_otherSide] at hn
  rw [gluingPerm_eq_sideGluing, gluingPerm_eq_sideGluing, one_mul] at hg
  have e := sign_sideGluing_eq_neg_one H.quasiRegular hπ (m.oldTet j, a)
  have e' := sign_sideGluing_eq_neg_one H'.quasiRegular hπ' (m.newTet k, φ a)
  rw [hn, hg, map_mul, map_mul, Equiv.Perm.sign_symm, map_mul, Equiv.Perm.sign_inv, hφ, mul_one,
    m.sign_numbering_keep hπ hπ' ⟨y.1, hy⟩] at e'
  rw [map_mul, map_mul, Equiv.Perm.sign_symm] at e
  exact mul_left_cancel (e'.trans e.symm)

/-- After a 2–3 move some positive numbering agrees with the given one on the other tetrahedra and
gives all five tetrahedra of the bipyramid one parity. -/
theorem exists_adapted_numbering (hπ : H.tri.IsPositiveNumbering o π)
    (hπ' : H'.tri.IsPositiveNumbering o π') :
    ∃ π'' : H'.tri.Tet → Perm (Fin 4), H'.tri.IsPositiveNumbering o π'' ∧
      (∀ t, π'' (m.keep t).1 = π t.1) ∧
      ∀ j k, Perm.sign (π'' (m.newTet k)) = Perm.sign (π (m.oldTet j)) := by
  classical
  let ρ : H'.tri.Tet → Perm (Fin 4) := fun t =>
    if h : t ∈ Set.range m.newTet then 1 else (π' t).symm * π (m.keep.symm ⟨t, h⟩).1
  have hρ : ∀ t, Perm.sign (ρ t) = 1 := fun t => by
    simp only [ρ]
    split_ifs with h
    · exact map_one _
    · have := m.sign_numbering_keep hπ hπ' (m.keep.symm ⟨t, h⟩)
      rw [Equiv.apply_symm_apply] at this
      rw [map_mul, Equiv.Perm.sign_symm, this, Int.units_mul_self]
  refine ⟨fun t => π' t * ρ t, isPositiveNumbering_mul H'.quasiRegular hπ' ρ hρ, fun t => ?_,
    fun j k => by rw [map_mul, hρ, mul_one, m.sign_numbering_bipyramid hπ hπ']⟩
  simp only [ρ, dif_neg (m.keep t).2]
  ext x
  simp [Equiv.Perm.mul_def]

end TwoThreeHMove

end SpineCalculus

end
