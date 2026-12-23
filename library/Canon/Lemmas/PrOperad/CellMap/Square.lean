/-
Data made to have a commutative square of given morphisms at two triangles.
-/
import Canon.Lemmas.PrOperad.CellMap.Sides
import Canon.PrTensor.OperadPairs

/-!
# Normalising a square

Let two triangles of data have the third edge in common, and let the morphisms on their other
edges be isomorphic to the sides of a square `f ≫ g = f' ≫ g'` that commutes strictly.  When
every automorphism of `f ≫ g` comes from one of `f`, naturally equivalent data have these
sides on the edges and identities on the triangles.

* `CellMap.exists_toHom_app_square`: this replacement, for the maps of simplicial sets.
* `exists_whiskerRight_proj_eq`: the automorphisms of `f ≫ proj i` come from `f`.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]

/-- A triangle whose isomorphism is a transport is that of the identity of the composite. -/
theorem triangle_transport {X Y Z : PrOp.Fam.{w} k} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : h = f ≫ g) : PrOp.triangle f g (eqToHom e) = PrOp.triangle f g (𝟙 (f ≫ g)) := by
  subst e
  rfl

/-- An automorphism of `f` followed by the projection to a member is that member of an
automorphism of `f`. -/
theorem exists_whiskerRight_proj_eq {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) (i : Fin Y.1)
    (β : f ≫ Hom.proj Y i ⟶ f ≫ Hom.proj Y i) :
    ∃ θ : f ⟶ f, PrOp.Fam.whiskerRight θ (Hom.proj Y i) = β := by
  let e : Hom.functor f ⋙ Pi.eval (fun j => Y.cat j) i ≅
      Hom.functor f ⋙ Pi.eval (fun j => Y.cat j) i :=
    Hom.multiIso β
  let σ : ∀ j, Hom.functor f ⋙ Pi.eval (fun j => Y.cat j) j ≅
      Hom.functor f ⋙ Pi.eval (fun j => Y.cat j) j :=
    Function.update (fun _ => Iso.refl _) i e
  refine ⟨Hom.homMk rfl (NatIso.pi' σ), cell_ext fun x => ?_⟩
  rw [cellApp_whiskerRight]
  refine funext fun j => ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact congrArg (fun τ : Hom.functor f ⋙ Pi.eval (fun j => Y.cat j) i ≅
      Hom.functor f ⋙ Pi.eval (fun j => Y.cat j) i => τ.hom.app x)
    (Function.update_self i e (fun _ => Iso.refl _))

namespace CellMap

variable {K : SSet.{w + 2}} (𝔽 : K ⟶ PrOp.{w} k) {a b b' c : K _⦋0⦌}
  {e₁ : SSet.Edge a b} {e₂ : SSet.Edge b c} {e₁' : SSet.Edge a b'} {e₂' : SSet.Edge b' c}
  {e : SSet.Edge a c}

/-- A map that sends the sides of two triangles with a common third edge to edges of morphisms
isomorphic to the sides of a strictly commutative square is naturally equivalent over pointed
sets to one that sends the two triangles to this square. -/
theorem exists_toHom_app_square (t : SSet.Edge.CompStruct e₁ e₂ e)
    (t' : SSet.Edge.CompStruct e₁' e₂' e) (hab : a ≠ b) (hab' : a ≠ b') (hbc : b ≠ c)
    (hbc' : b' ≠ c) (hac : a ≠ c) (h₁ : e₁.edge ≠ e₁'.edge) (h₂ : e₂.edge ≠ e₂'.edge)
    {X Y Y' Z : PrOp.Fam.{w} k} {f f₀ : X ⟶ Y} {g g₀ : Y ⟶ Z} {f' f₀' : X ⟶ Y'}
    {g' g₀' : Y' ⟶ Z} (hf : 𝔽.app _ e₁.edge = PrOp.edge f₀) (φ : f ⟶ f₀)
    (hg : 𝔽.app _ e₂.edge = PrOp.edge g₀) (ψ : g ⟶ g₀)
    (hf' : 𝔽.app _ e₁'.edge = PrOp.edge f₀') (φ' : f' ⟶ f₀')
    (hg' : 𝔽.app _ e₂'.edge = PrOp.edge g₀') (ψ' : g' ⟶ g₀')
    (hsq : f ≫ g = f' ≫ g')
    (hlift : ∀ β : f ≫ g ⟶ f ≫ g, ∃ θ : f ⟶ f, PrOp.Fam.whiskerRight θ g = β) :
    ∃ 𝔽' : K ⟶ PrOp.{w} k, AreNaturallyEquivalentOver (PrOp.proj.{w} k) 𝔽 𝔽' ∧
      𝔽'.app _ t.simplex = PrOp.triangle f g (𝟙 _) ∧
      𝔽'.app _ t'.simplex = PrOp.triangle f' g' (𝟙 _) := by
  obtain ⟨h₀, α, ht, he⟩ := exists_app_triangle 𝔽 t hf hg
  obtain ⟨h₀', α', ht', he'⟩ := exists_app_triangle 𝔽 t' hf' hg'
  obtain rfl : h₀ = h₀' := PrOp.edge_injective (he.symm.trans he')
  -- the isomorphism on the common edge makes the second triangle an identity
  let η : f ≫ g ⟶ h₀ := eqToHom hsq ≫ hcomp φ' ψ' ≫ Groupoid.inv α'
  obtain ⟨θ, hθ⟩ := hlift (η ≫ α ≫ hcomp (Groupoid.inv φ) (Groupoid.inv ψ))
  let p : Fin 5 → K _⦋1⦌ × Side.{w} k :=
    ![(e₁.edge, ⟨X, Y, f₀, f, θ ≫ φ⟩), (e₂.edge, ⟨Y, Z, g₀, g, ψ⟩),
      (e₁'.edge, ⟨X, Y', f₀', f', φ'⟩), (e₂'.edge, ⟨Y', Z, g₀', g', ψ'⟩),
      (e.edge, ⟨X, Z, h₀, f ≫ g, η⟩)]
  have hP : IsReplacementSet 𝔽 (Set.range p) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> assumption
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h h₁
        | exact absurd h.symm h₁
        | exact absurd h h₂
        | exact absurd h.symm h₂
        | exact absurd (edge_eq_iff h).1 hab
        | exact absurd (edge_eq_iff h).1.symm hab
        | exact absurd (edge_eq_iff h).1 hab'
        | exact absurd (edge_eq_iff h).1.symm hab'
        | exact absurd (edge_eq_iff h).2 hbc
        | exact absurd (edge_eq_iff h).2.symm hbc
        | exact absurd (edge_eq_iff h).2 hbc'
        | exact absurd (edge_eq_iff h).2.symm hbc'
    · rintro _ ⟨i, rfl⟩ x h
      have h' : ∀ {u v : K _⦋0⦌} (E : SSet.Edge u v), E.edge = K.σ 0 x → u = v := fun E hE =>
        (edge_eq_iff (e' := SSet.Edge.id x) hE).1.trans
          (edge_eq_iff (e' := SSet.Edge.id x) hE).2.symm
      fin_cases i <;> first
        | exact hab (h' e₁ h)
        | exact hbc (h' e₂ h)
        | exact hab' (h' e₁' h)
        | exact hbc' (h' e₂' h)
        | exact hac (h' e h)
  obtain ⟨𝔽', S, hnat, hS, -, htri⟩ := exists_replaced hP
  refine ⟨𝔽', hnat, ?_, ?_⟩
  · refine (htri t (θ ≫ φ) ψ η α ht (hS e₁ _ ⟨0, rfl⟩) (hS e₂ _ ⟨1, rfl⟩)
      (hS e _ ⟨4, rfl⟩)).trans (congrArg (PrOp.triangle f g) ?_)
    have h₃ : hcomp (Groupoid.inv (θ ≫ φ)) (Groupoid.inv ψ) =
        hcomp (Groupoid.inv φ) (Groupoid.inv ψ) ≫ PrOp.Fam.whiskerRight (Groupoid.inv θ) g := by
      rw [PrOp.Fam.whiskerRight, ← hcomp_comp, Category.comp_id, Groupoid.inv_eq_inv,
        Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.inv_comp]
    rw [conjCell, h₃, ← Category.assoc α, ← Category.assoc η, ← hθ, PrOp.Fam.whiskerRight,
      PrOp.Fam.whiskerRight, ← hcomp_comp, Groupoid.comp_inv, Category.comp_id]
    exact hcomp_id f g
  · refine (htri t' φ' ψ' η α' ht' (hS e₁' _ ⟨2, rfl⟩) (hS e₂' _ ⟨3, rfl⟩)
      (hS e _ ⟨4, rfl⟩)).trans
      ((congrArg (PrOp.triangle f' g') ?_).trans (triangle_transport hsq))
    dsimp only [η, conjCell]
    rw [Category.assoc, Category.assoc, ← Category.assoc (Groupoid.inv α'),
      Groupoid.inv_comp, Category.id_comp, ← hcomp_comp, Groupoid.comp_inv, Groupoid.comp_inv,
      hcomp_id, Category.comp_id]

end CellMap

end FactorizationHomology.Bridge

end
