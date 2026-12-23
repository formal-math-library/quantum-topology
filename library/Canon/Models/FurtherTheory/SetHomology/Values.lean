import Canon.Models.FurtherTheory.SetHomology.Existence

/-!
# Values of factorization homology with coefficients in sets

The elements of the value of factorization homology at a framed manifold are given by labelled
unions of cubes in it.

## Main definitions and results

* `FurtherTheory.SetHomology.onCubes`: the element of a labelled union of cubes.
* `FurtherTheory.SetHomology.exists_eq_onCubes`: all elements have this form.
-/

open CategoryTheory SSet Simplicial Opposite
open InfinityCat FactorizationHomology ChainFactorization ChainFactorization.TruthValueTheories

noncomputable section

namespace FurtherTheory.SetHomology

variable {n : ℕ} {A : Family (cubeFamilies.proj.{1} n)} {L : Family (FrOp.proj.{1} n)}

/-- A universal map from an algebra to the restriction of a functor of framed manifolds. -/
def IsUniversal (η : A.Hom (L.restrict (cubeFamilies.{1} n).ι)) : Prop :=
  ∀ T : Family (FrOp.proj.{1} n), T.IsStrong → ∀ φ : A.Hom (T.restrict (cubeFamilies.{1} n).ι),
    ∃! ψ : L.Hom T, ∀ x i z, ψ.app ((cubeFamilies.{1} n).ι.app _ x) i (η.app x i z) = φ.app x i z

/-- The labels of a union of `k` cubes. -/
abbrev Labels (A : Family (cubeFamilies.proj.{1} n)) (k : ℕ) : Type :=
  ∀ i, A.mem (cubesVertex (n := n) fun _ : Fin 1 => k) i

/-- The value of a functor at a piece. -/
abbrev Family.at (L : Family (FrOp.proj.{1} n)) (P : Piece n) : Type :=
  L.mem (FrOp.vertex (FrFam.single P)) (0 : Fin 1)

/-- The element given by a labelled union of cubes in a piece. -/
def onCubes (η : A.Hom (L.restrict (cubeFamilies.{1} n).ι)) {P : Piece n} {k : ℕ}
    (g : Emb1 (Sum.inl k) P) (c : Labels A k) : L.at P :=
  L.act (pieceEdge (FrFam.singleHom g)) (0 : Fin 1) fun i _ =>
    η.app (cubesVertex fun _ : Fin 1 => k) i (c i)

/-- A rectilinear embedding as a morphism of families of unions of cubes. -/
def rectSingle {k l : ℕ} (ρ : Emb1 (Sum.inl k : Piece n) (Sum.inl l)) (h : ρ.IsRect) :
    RectFam.cubes.{1} (n := n) (fun _ : Fin 1 => k) ⟶ RectFam.cubes fun _ : Fin 1 => l :=
  ⟨FrFam.singleHom ρ, fun _ => h⟩

variable {η : A.Hom (L.restrict (cubeFamilies.{1} n).ι)}

/-- The element does not change when the labels are moved to a larger union of cubes. -/
theorem onCubes_eq_of_joined {P : Piece n} {k l : ℕ} (ρ : Emb1 (Sum.inl k : Piece n) (Sum.inl l))
    (hρ : ρ.IsRect) {g' : Emb1 (Sum.inl k) P} {g : Emb1 (Sum.inl l) P}
    (hj : Joined g' (g.comp ρ)) (c : Labels A k) :
    onCubes η g' c = onCubes η g fun j => A.act (cubeEdge (rectSingle ρ hρ)) j fun i _ => c i := by
  have hj' : Joined (FrFam.singleHom.{1} g') (FrFam.singleHom ρ ≫ FrFam.singleHom g) :=
    FrFam.singleHom_comp ρ g ▸ hj.map FrFam.continuous_singleHom
  obtain ⟨s, hs₁, hs₀⟩ := (exists_edge_toSSet_iff_joined (TopCat.of
    (FrFam.single.{1} (Sum.inl k : Piece n) ⟶ FrFam.single P)) _ _).2 hj'
  rw [← FrFam.homEquiv'_eq] at hs₁ hs₀
  refine (L.act_comp (homotopyTriangle (FrFam.singleHom ρ) (FrFam.singleHom g) s hs₁ hs₀)
    _ _).trans ?_
  refine congrArg (L.act (pieceEdge (FrFam.singleHom g)) (0 : Fin 1)) (funext₂ fun j _ => ?_)
  exact (η.naturality (cubeEdge (rectSingle ρ hρ)) j fun i _ => c i).symm

/-- **All elements are given by labelled unions of cubes.** -/
theorem exists_eq_onCubes (hη : IsUniversal η) (hA : A.IsStrong) (hL : L.IsStrong) {P : Piece n}
    (v : L.at P) : ∃ (k : ℕ) (g : Emb1 (Sum.inl k) P) (c : Labels A k), v = onCubes η g c := by
  obtain ⟨ψ, hψ, -⟩ := hη (free hA) (isStrong_free hA) (freeUnit hA)
  obtain ⟨χ, hχ, -⟩ := existsUnique_hom hA hL η
  have h : (⟨fun x i z => χ.app x i (ψ.app x i z), fun u j z => by
      rw [ψ.naturality, χ.naturality]⟩ : L.Hom L) = ⟨fun _ _ z => z, fun _ _ _ => rfl⟩ :=
    (hη L hL η).unique (fun x i z => (congrArg _ (hψ x i z)).trans (hχ x i z)) fun _ _ _ => rfl
  have hv : χ.app _ _ (ψ.app _ _ v) = v :=
    congrArg (fun φ : L.Hom L => φ.app (FrOp.vertex (FrFam.single P)) (0 : Fin 1) v) h
  obtain ⟨⟨_, ⟨N, e, a⟩, rfl⟩, hd⟩ := (equivShrink (Elements A _ _)).surjective (ψ.app _ _ v)
  obtain ⟨f, rfl⟩ := exists_eq_pieceEdge e
  have hv' : v = L.act (pieceEdge f) (0 : Fin 1) fun w _ =>
      η.app (cubesVertex fun _ : Fin N => 1) w (a w) := by
    refine hv.symm.trans ((congrArg (χ.app _ _) (hd.symm.trans
      (equivShrink_value hA ⟨N, pieceEdge f, a⟩ (0 : Fin 1)))).trans
        ((χ.naturality (pieceEdge f) (0 : Fin 1) _).trans ?_))
    exact congrArg (L.act (pieceEdge f) (0 : Fin 1)) (funext₂ fun w _ =>
      hχ (cubesVertex fun _ : Fin N => 1) w (a w))
  let k := Nat.card (Σ _ : {w // FrFam.Hom.index f w = some (0 : Fin 1)}, Fin 1)
  have e : ∀ j : Fin 1, (Σ _ : {w // FrFam.Hom.index f w = some j}, Fin 1) ≃ Fin k := fun j => by
    obtain rfl := Subsingleton.elim 0 j
    exact Finite.equivFin _
  let u : ones n N ⟶ RectFam.cubes fun _ : Fin 1 => k :=
    RectFam.unionHom (k := fun _ => 1) (N := fun _ => k) e
  obtain ⟨y, -, hy, hyf⟩ := (isExact_unionHom (k := fun _ => 1) (N := fun _ => k) e).exists_comp_eq
    (fun _ : Unit => f) continuous_const some fun _ w => by
      rw [RectFam.index_unionHom.{1} (k := fun _ => 1) (N := fun _ => k) e]
      exact (Option.bind_fun_some _).symm
  obtain ⟨g, hg⟩ := FrFam.Hom.exists_slot (y ()) (congrFun (hy ()) (0 : Fin 1))
  have hf : u.1 ≫ FrFam.singleHom g = f := (congrArg (u.1 ≫ ·) (Subtype.ext (funext fun i => by
    obtain rfl := Subsingleton.elim (α := Fin 1) 0 i
    exact hg.symm))).trans (hyf ())
  refine ⟨k, g, fun j => A.act (cubeEdge u) j fun w _ => a w, hv'.trans ?_⟩
  refine (Family.act_congr (F := L) (congrArg pieceEdge hf.symm) (0 : Fin 1) _).trans
    ((L.act_comp_apply u.1 (FrFam.singleHom g) _ (0 : Fin 1)).trans ?_)
  exact congrArg (L.act (pieceEdge (FrFam.singleHom g)) (0 : Fin 1)) (funext₂ fun j _ =>
    (η.naturality (cubeEdge u) j fun w _ => a w).symm)

/-- **The values of factorization homology are free.** -/
theorem exists_isUniversal {G : (FunTensor (cubeFamilies.proj.{1} n) TypeProd.proj : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) TypeProd.proj : SSet.{1})}
    (hG : IsFactorizationHomology TypeProd.proj G)
    {a : (FunTensor (cubeFamilies.proj.{1} n) TypeProd.proj : SSet.{1}) _⦋0⦌}
    (P : A.Presents (toMap a)) : ∃ L : Family (FrOp.proj.{1} n), L.IsStrong ∧
      Nonempty (L.Presents (toMap (G.app _ a))) ∧
        ∃ η : A.Hom (L.restrict (cubeFamilies.{1} n).ι), IsUniversal η := by
  obtain ⟨R, hC, hD, hR, ⟨adj⟩⟩ := hG
  obtain ⟨L, ⟨Q⟩⟩ := Family.exists_presents (isSymMonFunctor_toMap (G.app _ a)).1
  exact ⟨L, (Family.isStrong_iff Q (isSymMonFunctor_toMap _).1).2 (isSymMonFunctor_toMap _), ⟨Q⟩,
    exists_universal hR adj P Q⟩

end FurtherTheory.SetHomology
