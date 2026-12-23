import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Paths

/-!
# The laws of composition in the decategorification

Horizontal composition in the completion is associative and unital up to isomorphism, so the
product of classes is associative and the classes of the identities are units.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ} {lam mu nu rho : X}

lemma GradedTwoQuiver.whisker_nil {Q : GradedTwoQuiver.{w} L X Γ} (a : Q.DiagramAlgebra k) :
    Q.whisker k [] [] a = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single p c =>
    rw [whisker_single, show Slice.whisker (Q := Q) [] [] = id from
      funext fun s => by simp [Slice.whisker], FreeMonoid.map_id]
    rfl

namespace TwoPresentation

namespace ShiftedPath

lemma heq_of_comp_eqToHom {A B A' B' : S.ShiftedPath lam mu} {u : A ⟶ B} {v : A' ⟶ B'} {e₁ : A = A'}
    {e₂ : B = B'} (h : u ≫ eqToHom e₂ = eqToHom e₁ ≫ v) : u ≍ v := by
  subst e₁ e₂
  simpa using heq_of_eq h

open GradedTwoQuiver (one_mem_homogeneousDiagrams)

lemma identity_hcomp (F : S.ShiftedPath lam mu) : (identity S mu).hcomp F = F :=
  ext' rfl (zero_add _)

lemma hcomp_identity (F : S.ShiftedPath lam mu) : F.hcomp (identity S lam) = F :=
  ext' (List.append_nil _) (add_zero _)

lemma hcomp_assoc (F : S.ShiftedPath nu rho) (G : S.ShiftedPath mu nu) (H : S.ShiftedPath lam mu) :
    (F.hcomp G).hcomp H = F.hcomp (G.hcomp H) :=
  ext' (List.append_assoc _ _ _) (add_assoc _ _ _)

lemma hcompHom_homMk {F F' : S.ShiftedPath mu nu} {G G' : S.ShiftedPath lam mu}
    {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.homogeneousDiagrams k mu F.path F'.path (F.shift - F'.shift))
    (hb : b ∈ S.quiver.homogeneousDiagrams k lam G.path G'.path (G.shift - G'.shift)) :
    hcompHom (homMk a ha) (homMk b hb) =
      homMk (M := F.hcomp G) (N := F'.hcomp G')
        (S.quiver.whisker k [] G.path a * S.quiver.whisker k F'.path [] b)
        (horizontal_mem G.weight_eq (by simp [hcomp]; abel) ha hb) :=
  rfl

lemma id_eq_homMk (M : S.ShiftedPath lam mu) :
    𝟙 M = homMk 1 (by simpa using one_mem_homogeneousDiagrams lam M.path) :=
  rfl

lemma exists_homMk {M N : S.ShiftedPath lam mu} (f : M ⟶ N) : ∃ a h, homMk a h = f := by
  obtain ⟨⟨a, h⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  exact ⟨a, h, rfl⟩

lemma hcompHom_id_left {F F' : S.ShiftedPath lam mu} (f : F ⟶ F') :
    hcompHom (𝟙 (identity S mu)) f ≫ eqToHom (identity_hcomp F') =
      eqToHom (identity_hcomp F) ≫ f := by
  obtain ⟨b, hb, rfl⟩ := exists_homMk f
  rw [id_eq_homMk, hcompHom_homMk]
  refine mk_comp_eqToHom (identity_hcomp F) (identity_hcomp F') _ hb ?_
  simp [GradedTwoQuiver.whisker_nil, identity]

lemma hcompHom_id_right {F F' : S.ShiftedPath lam mu} (f : F ⟶ F')
    (e₁ : F.hcomp (identity S lam) = F) (e₂ : F'.hcomp (identity S lam) = F') :
    hcompHom f (𝟙 (identity S lam)) ≫ eqToHom e₂ = eqToHom e₁ ≫ f := by
  obtain ⟨a, ha, rfl⟩ := exists_homMk f
  rw [id_eq_homMk, hcompHom_homMk]
  refine mk_comp_eqToHom e₁ e₂ _ ha ?_
  simp [GradedTwoQuiver.whisker_nil, identity]

lemma hcompHom_homMk_congr {mu' : X} {F F' : S.ShiftedPath mu nu} {G G' : S.ShiftedPath lam mu}
    {E E' : S.ShiftedPath mu' nu} {K K' : S.ShiftedPath lam mu'} (hM : F.hcomp G = E.hcomp K)
    (hN : F'.hcomp G' = E'.hcomp K') {a b a' b' : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.homogeneousDiagrams k mu F.path F'.path (F.shift - F'.shift))
    (hb : b ∈ S.quiver.homogeneousDiagrams k lam G.path G'.path (G.shift - G'.shift))
    (ha' : a' ∈ S.quiver.homogeneousDiagrams k mu' E.path E'.path (E.shift - E'.shift))
    (hb' : b' ∈ S.quiver.homogeneousDiagrams k lam K.path K'.path (K.shift - K'.shift))
    (h : S.quiver.whisker k [] G.path a * S.quiver.whisker k F'.path [] b =
      S.quiver.whisker k [] K.path a' * S.quiver.whisker k E'.path [] b') :
    hcompHom (homMk a ha) (homMk b hb) ≫ eqToHom hN =
      eqToHom hM ≫ hcompHom (homMk a' ha') (homMk b' hb') := by
  rw [hcompHom_homMk, hcompHom_homMk]
  exact mk_comp_eqToHom hM hN _ _ h

lemma hcompHom_assoc {F F' : S.ShiftedPath nu rho} {G G' : S.ShiftedPath mu nu} {H H' :
    S.ShiftedPath lam mu}
    (f : F ⟶ F') (g : G ⟶ G') (h : H ⟶ H') (e₁ : (F.hcomp G).hcomp H = F.hcomp (G.hcomp H))
    (e₂ : (F'.hcomp G').hcomp H' = F'.hcomp (G'.hcomp H')) :
    hcompHom (hcompHom f g) h ≫ eqToHom e₂ = eqToHom e₁ ≫ hcompHom f (hcompHom g h) := by
  obtain ⟨a, ha, rfl⟩ := exists_homMk f
  obtain ⟨b, hb, rfl⟩ := exists_homMk g
  obtain ⟨c, hc, rfl⟩ := exists_homMk h
  have key : S.quiver.whisker k [] H.path
        (S.quiver.whisker k [] G.path a * S.quiver.whisker k F'.path [] b) *
        S.quiver.whisker k (F'.path ++ G'.path) [] c =
      S.quiver.whisker k [] (G.path ++ H.path) a * S.quiver.whisker k F'.path []
        (S.quiver.whisker k [] H.path b * S.quiver.whisker k G'.path [] c) := by
    rw [map_mul, map_mul, GradedTwoQuiver.whisker_whisker, GradedTwoQuiver.whisker_whisker,
      GradedTwoQuiver.whisker_whisker, GradedTwoQuiver.whisker_whisker]
    simp only [List.nil_append, List.append_nil, _root_.mul_assoc]
  rw [hcompHom_homMk ha hb, hcompHom_homMk hb hc]
  exact hcompHom_homMk_congr e₁ e₂ _ hc ha _ key

lemma hcompHom_assoc_heq {F F' : S.ShiftedPath nu rho} {G G' : S.ShiftedPath mu nu}
    {H H' : S.ShiftedPath lam mu} (f : F ⟶ F') (g : G ⟶ G') (h : H ⟶ H') :
    hcompHom (hcompHom f g) h ≍ hcompHom f (hcompHom g h) :=
  heq_of_comp_eqToHom (hcompHom_assoc f g h (hcomp_assoc F G H) (hcomp_assoc F' G' H'))

lemma hcompHom_id_left_heq {F F' : S.ShiftedPath lam mu} (f : F ⟶ F') :
    hcompHom (𝟙 (identity S mu)) f ≍ f :=
  heq_of_comp_eqToHom (hcompHom_id_left f)

lemma hcompHom_id_right_heq {F F' : S.ShiftedPath lam mu} (f : F ⟶ F') :
    hcompHom f (𝟙 (identity S lam)) ≍ f :=
  heq_of_comp_eqToHom (hcompHom_id_right f (hcomp_identity F) (hcomp_identity F'))

end ShiftedPath

namespace Completion

/-- The identity composed on the left changes nothing. -/
def identityHcompIso (F : Completion S lam mu) : hcomp (of (ShiftedPath.identity S mu)) F ≅ F :=
  Mat_.karoubiReindexEqIso (Equiv.punitProd _) (fun i => ShiftedPath.identity_hcomp (F.X.X i.2))
    fun i j => (heq_of_eq (congrArg (fun u => ShiftedPath.hcompHom u (F.p i.2 j.2))
      (Mat_.id_apply_self _ _))).trans (ShiftedPath.hcompHom_id_left_heq (F.p i.2 j.2))

/-- The identity composed on the right changes nothing. -/
def hcompIdentityIso (F : Completion S lam mu) : hcomp F (of (ShiftedPath.identity S lam)) ≅ F :=
  Mat_.karoubiReindexEqIso (Equiv.prodPUnit _) (fun i => ShiftedPath.hcomp_identity (F.X.X i.1))
    fun i j => (heq_of_eq (congrArg (ShiftedPath.hcompHom (F.p i.1 j.1))
      (Mat_.id_apply_self _ _))).trans (ShiftedPath.hcompHom_id_right_heq (F.p i.1 j.1))

/-- Composition is associative. -/
def hcompAssocIso (F : Completion S nu rho) (G : Completion S mu nu) (H : Completion S lam mu) :
    hcomp (hcomp F G) H ≅ hcomp F (hcomp G H) :=
  Mat_.karoubiReindexEqIso (Equiv.prodAssoc _ _ _)
    (fun i => ShiftedPath.hcomp_assoc (F.X.X i.1.1) (G.X.X i.1.2) (H.X.X i.2))
    fun i j => ShiftedPath.hcompHom_assoc_heq (F.p i.1.1 j.1.1) (G.p i.1.2 j.1.2) (H.p i.2 j.2)

end Completion

namespace K0

/-- The class of the identity is a left unit. -/
theorem one_mul (x : K0 S lam mu) : mul S lam mu mu (one S mu) x = x :=
  DFunLike.congr_fun (f := mul S lam mu mu (one S mu)) (g := AddMonoidHom.id _)
    (SplitK0.hom_ext fun F =>
      (mul_of_of _ F).trans (SplitK0.of_eq_of_iso (Completion.identityHcompIso F))) x

/-- The class of the identity is a right unit. -/
theorem mul_one (x : K0 S lam mu) : mul S lam lam mu x (one S lam) = x :=
  DFunLike.congr_fun (f := (mul S lam lam mu).flip (one S lam)) (g := AddMonoidHom.id _)
    (SplitK0.hom_ext fun F =>
      (mul_of_of F _).trans (SplitK0.of_eq_of_iso (Completion.hcompIdentityIso F))) x

/-- The product is associative. -/
theorem mul_assoc (x : K0 S nu rho) (y : K0 S mu nu) (z : K0 S lam mu) :
    mul S lam mu rho (mul S mu nu rho x y) z = mul S lam nu rho x (mul S lam mu nu y z) := by
  refine DFunLike.congr_fun (f := mul S lam mu rho (mul S mu nu rho x y))
    (g := (mul S lam nu rho x).comp (mul S lam mu nu y)) (SplitK0.hom_ext fun H => ?_) z
  refine DFunLike.congr_fun (f := ((mul S lam mu rho).flip (of H)).comp (mul S mu nu rho x))
    (g := (mul S lam nu rho x).comp ((mul S lam mu nu).flip (of H))) (SplitK0.hom_ext fun G => ?_) y
  refine DFunLike.congr_fun
    (f := ((mul S lam mu rho).flip (of H)).comp ((mul S mu nu rho).flip (of G)))
    (g := (mul S lam nu rho).flip (mul S lam mu nu (of G) (of H)))
    (SplitK0.hom_ext fun F => ?_) x
  show mul S lam mu rho (mul S mu nu rho (of F) (of G)) (of H) =
    mul S lam nu rho (of F) (mul S lam mu nu (of G) (of H))
  simp only [mul_of_of]
  exact SplitK0.of_eq_of_iso (Completion.hcompAssocIso F G H)

end K0

end TwoPresentation

end Canon

end
