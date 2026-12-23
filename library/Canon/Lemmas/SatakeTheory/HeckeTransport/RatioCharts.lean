import Canon.Lemmas.SatakeTheory.HeckeAssembly.RatioIso

/-!
# The product of a line with a ratio given at enough points

When the maps between two lines on a prestack are identified with the elements of a third at some
points to which all are isomorphic, the product of the third with the first is the second.

## Main results

* `SatakeTheory.HeckeTransport.exists_tensorIso_of_charts`
-/

noncomputable section

universe u v

open CategoryTheory DerivedGeometry LanglandsStatement
open scoped TensorProduct

namespace SatakeTheory.HeckeTransport

variable {k : Type u} [CommRing k] {Y : ClassicalPrestack k}

section Conj

variable (L L' : StackLine Y) {a b : Y.obj} (g : a ⟶ b) (g' : b ⟶ a)
  (h : g ≫ g' = 𝟙 a) (h' : g' ≫ g = 𝟙 b)

include h in
theorem map_map_algebra (r : Y.p.obj a) : (Y.p.map g').hom ((Y.p.map g).hom r) = r := by
  have := congrArg (fun f => (Y.p.map f).hom r) h
  simpa using this

include h in
theorem line_map_map (x : L.module a) : L.map g' (L.map g x) = x :=
  (L.map_comp g g' x).symm.trans ((congrArg (fun f => L.map f x) h).trans (L.map_id a x))

/-- Maps of the values of two lines, carried along an isomorphism. -/
def conjRatio (u : L.module a →ₗ[Y.p.obj a] L'.module a) :
    L.module b →ₗ[Y.p.obj b] L'.module b where
  toFun x := L'.map g (u (L.map g' x))
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    rw [L.map_smul, map_smul, L'.map_smul, map_map_algebra g' g h', RingHom.id_apply]

end Conj

variable {L L' N : StackLine Y} {C : Type v} (F : C → Y.obj)

/-- **The product of a line with its ratio to another is the other**: the ratio is only given at
some points to which all are isomorphic. -/
theorem exists_tensorIso_of_charts (hF : ∀ a, ∃ (c : C) (g : a ⟶ F c), IsIso g)
    (θ : ∀ c, (L.module (F c) →ₗ[Y.p.obj (F c)] L'.module (F c)) →ₗ[Y.p.obj (F c)] N.module (F c))
    (hθ : ∀ c, Submodule.span (Y.p.obj (F c)) (Set.range (θ c)) = ⊤)
    (hn : ∀ {c d : C} (f : F c ⟶ F d) (u : L.module (F c) →ₗ[Y.p.obj (F c)] L'.module (F c))
      (v : L.module (F d) →ₗ[Y.p.obj (F d)] L'.module (F d)),
      (∀ x, v (L.map f x) = L'.map f (u x)) → N.map f (θ c u) = θ d v) :
    ∃ φ : StackLine.Iso (L.tensor N) L', ∀ c x u, φ.app (F c) (x ⊗ₜ θ c u) = u x := by
  choose c g hg using hF
  have e₁ a : g a ≫ inv (g a) = 𝟙 a := IsIso.hom_inv_id _
  have e₂ a : inv (g a) ≫ g a = 𝟙 (F (c a)) := IsIso.inv_hom_id _
  let θ' a : (L.module a →ₗ[Y.p.obj a] L'.module a) →ₗ[Y.p.obj a] N.module a :=
    { toFun := fun u => N.map (inv (g a)) (θ (c a) (conjRatio L L' (g a) (inv (g a)) (e₂ a) u))
      map_add' := fun u v => by
        rw [← map_add, ← map_add]
        exact congrArg (fun w => N.map (inv (g a)) (θ (c a) w))
          (LinearMap.ext fun x => map_add (L'.map (g a)) _ _)
      map_smul' := fun r u => by
        have h : conjRatio L L' (g a) (inv (g a)) (e₂ a) (r • u) =
            (Y.p.map (g a)).hom r • conjRatio L L' (g a) (inv (g a)) (e₂ a) u :=
          LinearMap.ext fun x => L'.map_smul (g a) r _
        rw [h, map_smul, N.map_smul, map_map_algebra (g a) (inv (g a)) (e₁ a), RingHom.id_apply] }
  have key {a b : Y.obj} (f : a ⟶ b) (u : L.module a →ₗ[Y.p.obj a] L'.module a)
      (v : L.module b →ₗ[Y.p.obj b] L'.module b) (h : ∀ x, v (L.map f x) = L'.map f (u x)) :
      N.map f (θ' a u) = θ' b v := by
    have h₁ := hn (inv (g a) ≫ f ≫ g b) (conjRatio L L' (g a) (inv (g a)) (e₂ a) u)
      (conjRatio L L' (g b) (inv (g b)) (e₂ b) v) fun x => by
        change L'.map (g b) (v (L.map (inv (g b)) _)) = L'.map _ (L'.map (g a) (u _))
        rw [L.map_comp, L.map_comp, line_map_map L (g b) (inv (g b)) (e₁ b), h, L'.map_comp,
          L'.map_comp, line_map_map L' (g a) (inv (g a)) (e₁ a)]
    change N.map f (N.map (inv (g a)) _) = N.map (inv (g b)) _
    rw [← h₁, N.map_comp, N.map_comp, line_map_map N (g b) (inv (g b)) (e₁ b)]
  obtain ⟨φ, hφ⟩ := HeckeAssembly.exists_tensorIso_of_ratio θ' (fun a => by
    refine Submodule.eq_top_iff'.2 fun y => Submodule.subset_span ?_
    obtain ⟨w, hw⟩ : N.map (g a) y ∈ LinearMap.range (θ (c a)) := by
      rw [← Submodule.span_eq (LinearMap.range (θ (c a)))]
      exact hθ (c a) ▸ Submodule.mem_top
    refine ⟨conjRatio L L' (inv (g a)) (g a) (e₁ a) w, ?_⟩
    have h : conjRatio L L' (g a) (inv (g a)) (e₂ a)
        (conjRatio L L' (inv (g a)) (g a) (e₁ a) w) = w := LinearMap.ext fun x =>
      (line_map_map L' (inv (g a)) (g a) (e₂ a) _).trans
        (congrArg w (line_map_map L (inv (g a)) (g a) (e₂ a) x))
    change N.map (inv (g a)) (θ (c a) _) = y
    rw [h, hw, line_map_map N (g a) (inv (g a)) (e₁ a)]) key
  refine ⟨φ, fun d x u => ?_⟩
  have h : θ' (F d) u = θ d u := hn (inv (g (F d))) _ _ fun x =>
    (line_map_map L' (g (F d)) (inv (g (F d))) (e₁ _) _).symm
  rw [← h]
  exact hφ _ x u

end SatakeTheory.HeckeTransport

end
