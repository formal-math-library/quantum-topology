import Canon.Models.FinalPoint.Header

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory

noncomputable section

namespace SSet

open SSet

/-- The objects of the face of `F` at `initSeg h` are those of `F`. -/
theorem obj_initSeg {m k : ℕ} (h : k ≤ m) (F : Spc.{u} _⦋m⦌) (j : Fin (k + 1)) :
    (Spc.{u}.map (initSeg h).op F).obj ⟨⟨j⟩⟩ = F.obj ⟨⟨Fin.castLE (Nat.succ_le_succ h) j⟩⟩ :=
  rfl

/-- The hom components of the face of `F` at `initSeg h`: the thickening functor's map, then
`F`'s. -/
theorem map_initSeg {m k : ℕ} (h : k ≤ m) (F : Spc.{u} _⦋m⦌) (a b) :
    (Spc.{u}.map (initSeg h).op F).map a b =
      (SimplicialThickening.functor (initSeg h).toOrderHom.uliftMap).map a b ≫
        F.map _ _ :=
  rfl

/-- H2 PROVED: the tail lemma at every `(m, k)` with `k ≤ m + 1`. -/
theorem tailExt : TailExt.{u} := by
  intro m k _ F G htail hface
  have hobj : ∀ X, F.obj X = G.obj X := by
    rintro ⟨⟨x⟩⟩
    by_cases hx : k ≤ x.val
    · rw [(htail x hx).1, (htail x hx).2]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact congrArg (fun A => A.obj ⟨⟨⟨x.val, show x.val < k' + 1 by omega⟩⟩⟩)
        (hface k' (by omega) rfl)
  refine EnrichedFunctor.ext _ hobj fun X Y => ?_
  obtain ⟨⟨x⟩⟩ := X
  obtain ⟨⟨y⟩⟩ := Y
  by_cases hy : k ≤ y.val
  · exact hom_ext_of_eq_ptK (htail y hy).2 _ _
  by_cases hxy : y < x
  · exact hom_ext_of_lt _ _ (show (ULift.up y : ULift.{u} (Fin _)) < ULift.up x from hxy) _ _
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk' : k' ≤ m := by omega
  have e := EnrichedFunctor.map_eqToHom_of_eq (hface k' hk' rfl)
    ⟨⟨⟨x.val, show x.val < k' + 1 by omega⟩⟩⟩ ⟨⟨⟨y.val, show y.val < k' + 1 by omega⟩⟩⟩
  rw [map_initSeg, map_initSeg] at e
  have hepi := epi_functor_map (initSeg hk').toOrderHom.uliftMap (fun _ _ hab => hab)
    ⟨⟨⟨x.val, show x.val < k' + 1 by omega⟩⟩⟩ ⟨⟨⟨y.val, show y.val < k' + 1 by omega⟩⟩⟩
    fun c _ hc => ⟨⟨⟨c.down.val, show c.down.val < k' + 1 by
      have : c.down.val ≤ y.val := hc
      omega⟩⟩, rfl⟩
  exact hepi.left_cancellation _ _ ((Category.assoc _ _ _).symm.trans e)

end SSet
