/-
Homomorphisms on the first homology group from the values on closed curves.
-/
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Manifold.LinkingForm.Cochain
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularHomology.LoopChain

/-!
# Homomorphisms on the first homology group

A function of closed curves that is invariant under free homotopies and additive for loops with one
base point is given by a homomorphism on the first homology group.

## Main results

* `AlgebraicTopology.exists_hom_of_pathValues`: the same for functions of paths.
* `AlgebraicTopology.exists_hom_of_loopValues`: the homomorphism.
-/

open CategoryTheory Simplicial Opposite Hurewicz

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {A : Type*} [AddCommGroup A]

/-- **Functions of paths that are additive and invariant under homotopies** give homomorphisms on
the first homology group. -/
theorem exists_hom_of_pathValues (n : ∀ a b : X, Path a b → A)
    (hh : ∀ a b (γ γ' : Path a b), γ.Homotopic γ' → n a b γ = n a b γ')
    (ht : ∀ a b c (γ : Path a b) (δ : Path b c), n a c (γ.trans δ) = n a b γ + n b c δ) :
    ∃ κ : (singularChainComplexB ℤ X).homology 1 →+ A, ∀ x (γ : Path x x),
      κ (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) = n x x γ := by
  have hc {a b a' b' : X} (γ : Path a b) (γ' : Path a' b') (h : ∀ t, γ t = γ' t) :
      n a b γ = n a' b' γ' := by
    obtain rfl : a = a' := by rw [← γ.source, ← γ'.source, h]
    obtain rfl : b = b' := by rw [← γ.target, ← γ'.target, h]
    obtain rfl : γ = γ' := Path.ext (funext h)
    rfl
  let φ : singularCochain X A 1 := fun s => n _ _ (simplexPath s)
  have hφ : φ ∈ singularCocyclesB ℤ X A 1 := by
    rw [singularCocyclesB, LinearMap.mem_ker]
    funext τ
    rw [singularCoboundary_one_apply]
    have f := (TopCat.of X).toSSetObjEquiv _ τ
    have h := hh _ _ _ _ (edgePath_homotopic.map ((TopCat.of X).toSSetObjEquiv _ τ))
    rw [Path.map_trans, ht] at h
    have h2 : φ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) = n _ _ ((edgePath 2 0 1 rfl rfl).map
        ((TopCat.of X).toSSetObjEquiv _ τ).continuous) := hc _ _ fun t => rfl
    have h0 : φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) = n _ _ ((edgePath 0 1 2 rfl rfl).map
        ((TopCat.of X).toSSetObjEquiv _ τ).continuous) := hc _ _ fun t => rfl
    have h1 : φ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) = n _ _ ((edgePath 1 0 2 rfl rfl).map
        ((TopCat.of X).toSSetObjEquiv _ τ).continuous) := hc _ _ fun t => rfl
    rw [h0, h1, h2, ← h]
    simp
  refine ⟨(singularCohomologyB.kronecker ℤ X A 1 (Submodule.Quotient.mk ⟨φ, hφ⟩)).toAddMonoidHom,
    fun x γ => ?_⟩
  refine (FurtherProofs.RationalSurgery.AlgebraicTopology.kronecker_mk_loopClass
    ⟨φ, hφ⟩ γ).trans ?_
  rw [← pathSimplex_eq_ofPath]
  exact hc _ _ (simplexPath_pathSimplex_apply γ)

/-- **Functions of closed curves** that are invariant under free homotopies and additive for loops
with one base point come from homomorphisms on the first homology group. -/
theorem exists_hom_of_loopValues (W : C(Circle, X) → A)
    (hh : ∀ c c' : C(Circle, X), c.Homotopic c' → W c = W c')
    (ht : ∀ (x : X) (p q : Path x x) (c d e : C(Circle, X)),
      (∀ t : unitInterval, c (Circle.exp (2 * Real.pi * t)) = p t) →
      (∀ t : unitInterval, d (Circle.exp (2 * Real.pi * t)) = q t) →
      (∀ t : unitInterval, e (Circle.exp (2 * Real.pi * t)) = (p.trans q) t) → W e = W c + W d) :
    ∃ κ : (singularChainComplexB ℤ X).homology 1 →+ A, ∀ c : C(Circle, X),
      κ (cycleClass ℤ (singularChainComplexB ℤ X) 1
        ((singularChainLinearEquivFinsupp ℤ X 1).symm (loopChain c))) = W c := by
  choose ℓ hℓ using fun (x : X) (p : Path x x) => FundamentalGroup.exists_circleMap p
  let V (x : X) (p : Path x x) : A := W (ℓ x p)
  have hVh {x : X} {p q : Path x x} (h : p.Homotopic q) : V x p = V x q :=
    hh _ _ (FundamentalGroup.homotopic_of_path_homotopic h (hℓ x p) (hℓ x q))
  have hVt (x : X) (p q : Path x x) : V x (p.trans q) = V x p + V x q :=
    ht x p q _ _ _ (hℓ x p) (hℓ x q) (hℓ x _)
  have hVc {x y : X} (p : Path x x) (q : Path y y) (h : ∀ t, p t = q t) : V x p = V y q := by
    obtain rfl : x = y := by rw [← p.source, ← q.source, h]
    obtain rfl : p = q := Path.ext (funext h)
    rfl
  -- base points in the components
  let β (a : X) : X := (Quotient.mk (pathSetoid X) a).out
  have τ (a : X) : Path (β a) a := (@Quotient.mk_out X (pathSetoid X) a : Joined (β a) a).somePath
  have hβ {a b : X} (γ : Path a b) : β a = β b :=
    congrArg Quotient.out (Quotient.sound (s := pathSetoid X) ⟨γ⟩)
  have hdiv {x a b c : X} (p : Path x a) (q : Path x b) (r : Path x c) (γ : Path a b)
      (δ : Path b c) : V x (p.trans ((γ.trans δ).trans r.symm)) =
        V x (p.trans (γ.trans q.symm)) + V x (q.trans (δ.trans r.symm)) := by
    rw [← hVt]
    refine hVh ?_
    rw [← FundamentalGroupoid.fromPath_eq_iff_homotopic]
    change FundamentalGroupoid.fromPath (.mk p) ≫ (FundamentalGroupoid.fromPath (.mk γ) ≫
      FundamentalGroupoid.fromPath (.mk δ)) ≫ Groupoid.inv (FundamentalGroupoid.fromPath (.mk r)) =
      (FundamentalGroupoid.fromPath (.mk p) ≫ FundamentalGroupoid.fromPath (.mk γ) ≫
        Groupoid.inv (FundamentalGroupoid.fromPath (.mk q))) ≫
      FundamentalGroupoid.fromPath (.mk q) ≫ FundamentalGroupoid.fromPath (.mk δ) ≫
        Groupoid.inv (FundamentalGroupoid.fromPath (.mk r))
    simp
  obtain ⟨κ, hκ⟩ := exists_hom_of_pathValues
    (fun a b γ => V (β a) ((τ a).trans (γ.trans ((τ b).cast (hβ γ) rfl).symm)))
    (fun a b γ γ' h => hVh (Path.Homotopic.hcomp (.refl _) (Path.Homotopic.hcomp h (.refl _))))
    (fun a b c γ δ => by
      refine (hdiv _ ((τ b).cast (hβ γ) rfl) _ _ _).trans (congrArg₂ (· + ·) rfl ?_)
      refine hVc _ _ fun t => Path.trans_apply_congr (fun _ => rfl)
        (Path.trans_apply_congr (fun _ => rfl) fun _ => rfl) t)
  refine ⟨κ, fun c => ?_⟩
  have hc : FundamentalGroup.RepresentsLoop (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop c))) c :=
    FundamentalGroup.representsLoop_circleClass c
  rw [cycleClass_loopChain hc, hκ]
  exact hh _ _ (FundamentalGroup.homotopic_of_conj (τ (c 1)) (FundamentalGroup.circleLoop c)
    (hℓ _ _) fun t => rfl)

end AlgebraicTopology
