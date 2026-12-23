import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.ClassCount

/-!
# Homotopy equalisers

Let `G` be a complex of functors and `S E → T E ⇉ U E` a natural fork. There is a complex of
functors that is exact at `E` if and only if `G(S E)` is the homotopy equaliser of the two maps from
`G(T E)` to `G(U E)`. In this case the cohomology at `T E` and `U E` bounds the one at `S E`.

## Main definitions

* `EtaleCohomology.fork`: the complex of a fork.

## Main results

* `EtaleCohomology.isExactAt_fork`: a criterion for exactness.
* `EtaleCohomology.hasClassesLE_of_fork`: the number of cohomology classes.
-/

universe v₁ u₁ v₂ u₂ w

open CategoryTheory StatementNotions.EtaleCohomology StatementNotions.EtaleCohomology.FunctorComplex
open ComparisonTheorems.GeometricCanonicalBasis

namespace Supplements.EtaleCohomology

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (G : FunctorComplex.{w} C)
  {S T U : D ⥤ C}

/-- The differential of the complex of a fork. -/
def forkD (α : S ⟶ T) (β γ : T ⟶ U) (n : ℤ) (E : D) :
    G.obj (n + 1 + 1) (S.obj E) × G.obj (n + 1) (T.obj E) × G.obj n (U.obj E) →+
      G.obj (n + 1 + 1 + 1) (S.obj E) × G.obj (n + 1 + 1) (T.obj E) × G.obj (n + 1) (U.obj E) :=
  .mk' (fun x ↦ (G.d _ _ x.1, G.map _ (α.app E) x.1 - G.d _ _ x.2.1,
    G.map _ (β.app E) x.2.1 - G.map _ (γ.app E) x.2.1 + G.d _ _ x.2.2)) fun x y ↦ by
      refine Prod.ext (map_add _ _ _) (Prod.ext ?_ ?_) <;> simp <;> abel

variable {α : S ⟶ T} {β γ : T ⟶ U} (h : α ≫ β = α ≫ γ)

/-- The complex of a fork `S E → T E ⇉ U E`: in degree `n` the product of the values of `G` in the
degrees `n + 2`, `n + 1` and `n`. -/
def fork : FunctorComplex.{w} D where
  X n := prodFunctor (S ⋙ G.X (n + 1 + 1)) (prodFunctor (T ⋙ G.X (n + 1)) (U ⋙ G.X n))
  differential n :=
    { app E := AddCommGrpCat.ofHom (forkD G α β γ n E)
      naturality E E' f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ by
        refine Prod.ext (G.d_map _ _ x.1) (Prod.ext ?_ ?_)
        · change G.map _ _ (G.map _ _ x.1) - G.d _ _ (G.map _ _ x.2.1) =
            G.map _ _ (G.map _ _ x.1 - G.d _ _ x.2.1)
          rw [map_sub, d_map, ← map_comp, ← map_comp, α.naturality]
        · change G.map _ _ (G.map _ _ x.2.1) - G.map _ _ (G.map _ _ x.2.1) +
            G.d _ _ (G.map _ _ x.2.2) =
              G.map _ _ (G.map _ _ x.2.1 - G.map _ _ x.2.1 + G.d _ _ x.2.2)
          rw [map_add, map_sub, d_map, ← map_comp, ← map_comp, ← map_comp, ← map_comp,
            β.naturality, γ.naturality] }
  differential_comp n := NatTrans.ext <| funext fun E ↦ AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun x ↦ by
      refine Prod.ext (G.d_d _ x.1) (Prod.ext ?_ ?_)
      · change G.map _ _ (G.d _ _ x.1) - G.d _ _ (G.map _ _ x.1 - G.d _ _ x.2.1) = 0
        rw [map_sub, d_d, sub_zero, d_map, sub_self]
      · change G.map _ _ (G.map _ _ x.1 - G.d _ _ x.2.1) -
          G.map _ _ (G.map _ _ x.1 - G.d _ _ x.2.1) +
            G.d _ _ (G.map _ _ x.2.1 - G.map _ _ x.2.1 + G.d _ _ x.2.2) = 0
        have h' : α.app E ≫ β.app E = α.app E ≫ γ.app E := NatTrans.congr_app h E
        rw [map_sub, map_sub, map_add, map_sub, d_d, ← map_comp, h', ← map_comp, d_map, d_map]
        abel

variable {G h} {n : ℤ} {E : D}

/-- Exactness of the complex of a fork in terms of elements. -/
theorem isExactAt_fork_iff : (fork G h).IsExactAt n E ↔
    ∀ (x : G.obj (n + 1 + 1 + 1) (S.obj E)) (y : G.obj (n + 1 + 1) (T.obj E))
      (z : G.obj (n + 1) (U.obj E)), G.d _ _ x = 0 → G.map _ (α.app E) x = G.d _ _ y →
      G.map _ (β.app E) y - G.map _ (γ.app E) y + G.d _ _ z = 0 → ∃ a b c, G.d _ _ a = x ∧
        G.map _ (α.app E) a - G.d _ _ b = y ∧
        G.map _ (β.app E) b - G.map _ (γ.app E) b + G.d _ _ c = z := by
  refine ⟨fun h x y z hx hy hz ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨⟨a, b, c⟩, h⟩ := h (x, y, z) (Prod.ext hx (Prod.ext (sub_eq_zero.2 hy) hz))
    exact ⟨a, b, c, congr_arg (·.1) h, congr_arg (·.2.1) h, congr_arg (·.2.2) h⟩
  · obtain ⟨a, b, c, h₁, h₂, h₃⟩ := h x.1 x.2.1 x.2.2 (congr_arg (·.1) hx)
      (sub_eq_zero.1 (congr_arg (·.2.1) hx)) (congr_arg (·.2.2) hx)
    exact ⟨(a, b, c), Prod.ext h₁ (Prod.ext h₂ h₃)⟩

/-- The complex of a fork is exact, if `G` is exact at `S E` and `T E` and if the cocycles at `U E`
come from `S E` and `T E`. -/
theorem isExactAt_fork (hS : G.IsExactAt (n + 1 + 1) (S.obj E)) (hT : G.IsExactAt (n + 1) (T.obj E))
    (hU : ∀ z : G.obj (n + 1) (U.obj E), G.d _ _ z = 0 → ∃ a b c, G.d _ _ a = 0 ∧
      G.map _ (α.app E) a = G.d _ _ b ∧
      G.map _ (β.app E) b - G.map _ (γ.app E) b + G.d _ _ c = z) :
    (fork G h).IsExactAt n E := by
  have h' : α.app E ≫ β.app E = α.app E ≫ γ.app E := NatTrans.congr_app h E
  refine isExactAt_fork_iff.2 fun x y z hx hy hz ↦ ?_
  obtain ⟨a, rfl⟩ := hS x hx
  obtain ⟨b, hb⟩ := hT (G.map _ (α.app E) a - y) (by rw [map_sub, d_map, hy, sub_self])
  obtain ⟨a', b', c, ha', hb', hc⟩ := hU (z - (G.map _ (β.app E) b - G.map _ (γ.app E) b)) (by
    rw [map_sub, map_sub, d_map, d_map, hb, map_sub, map_sub, ← map_comp, ← map_comp, h', ← hz]
    abel)
  refine ⟨a + a', b + b', c, by rw [map_add, ha', add_zero], ?_, ?_⟩
  · rw [map_add, map_add, hb, hb']
    abel
  · rw [map_add, map_add, ← sub_eq_zero, ← sub_eq_zero.2 hc]
    abel

/-- If the complex of a fork is exact, the classes at `T E` and `U E` bound those at `S E`. -/
theorem hasClassesLE_of_fork (hE : (fork G h).IsExactAt n E) {m m' : ℕ}
    (hT : HasClassesLE G (n + 1 + 1) m (T.obj E)) (hU : HasClassesLE G (n + 1) m' (U.obj E)) :
    HasClassesLE G (n + 1 + 1) (m * m') (S.obj E) := by
  have h' : α.app E ≫ β.app E = α.app E ≫ γ.app E := NatTrans.congr_app h E
  obtain ⟨b, hb⟩ := hT
  obtain ⟨c, hc⟩ := hU
  let P i x := ∃ y, G.d _ _ y = G.map _ (α.app E) x - b i ∧ G.d _ _ x = 0
  let Q j x := ∃ y z, G.d _ _ y = G.map _ (α.app E) x ∧ G.d _ _ x = 0 ∧
    G.d _ _ z = G.map _ (β.app E) y - G.map _ (γ.app E) y - c j
  refine hasClassesLE_of_family (ι := Fin m × Fin m') (by simp)
    (fun i ↦ Classical.epsilon (P i.1) + Classical.epsilon (Q i.2)) fun x hx ↦ ?_
  obtain ⟨i, y, hy⟩ := hb (G.map _ (α.app E) x) (by rw [d_map, hx, map_zero])
  obtain ⟨y₁, hy₁, hx₁⟩ : P i (Classical.epsilon (P i)) := Classical.epsilon_spec ⟨x, y, hy, hx⟩
  set x₁ := Classical.epsilon (P i)
  have hx' : G.d _ _ (x - x₁) = 0 := by rw [map_sub, hx, hx₁, sub_zero]
  have hy' : G.d _ _ (y - y₁) = G.map _ (α.app E) (x - x₁) := by
    rw [map_sub, map_sub, hy, hy₁, sub_sub_sub_cancel_right]
  obtain ⟨j, z, hz⟩ := hc (G.map _ (β.app E) (y - y₁) - G.map _ (γ.app E) (y - y₁)) (by
    rw [map_sub, d_map, d_map, hy', ← map_comp, ← map_comp, h', sub_self])
  obtain ⟨y₂, z₂, hy₂, hx₂, hz₂⟩ : Q j (Classical.epsilon (Q j)) :=
    Classical.epsilon_spec ⟨x - x₁, y - y₁, z, hy', hx', hz⟩
  set x₂ := Classical.epsilon (Q j)
  obtain ⟨a, b, c, ha, -, -⟩ := isExactAt_fork_iff.1 hE (x - x₁ - x₂) (y - y₁ - y₂) (z₂ - z)
    (by rw [map_sub, hx', hx₂, sub_zero]) (by rw [map_sub, map_sub _ _ y₂, hy', hy₂]) (by
      rw [map_sub, map_sub _ _ y₂, map_sub _ z₂, hz, hz₂]
      abel)
  exact ⟨(i, j), a, ha.trans (sub_sub x x₁ x₂)⟩

end Supplements.EtaleCohomology
