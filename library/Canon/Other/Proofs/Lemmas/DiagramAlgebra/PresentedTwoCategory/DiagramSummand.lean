import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.K0Category
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.StrandPowers

/-!
# Summands of paths without grading

When the grading group is trivial every combination of diagrams is a 2-arrow of degree zero, so a
path and a combination of diagrams that is idempotent modulo the relations give an object of the
idempotent completion, and combinations that the idempotents fix give its morphisms.

## Main definitions

* `Canon.TwoPresentation.diagramSummand`, `Canon.TwoPresentation.diagramHom`

## Main statements

* `Canon.TwoPresentation.of_hcomp_diagramSummand`: composites are cut by juxtaposed idempotents.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ] [Subsingleton Γ]

namespace TwoPresentation

open GradedTwoQuiver

variable {S : TwoPresentation.{w} k L X Γ} {lam mu nu : X}

lemma mem_homogeneousDiagrams_of_subsingleton {x y : List L} {n : Γ}
    {a : S.quiver.DiagramAlgebra k} (ha : a ∈ S.quiver.diagrams k x y) :
    a ∈ S.quiver.homogeneousDiagrams k lam x y n :=
  MonoidAlgebra.supported_mono (fun p (h : IsDiagram x (FreeMonoid.toList p) y) =>
    (⟨h, Subsingleton.elim _ _⟩ : IsDiagram x (FreeMonoid.toList p) y ∧
      diagramDegree lam (FreeMonoid.toList p) = n)) ha

variable {x y z : List L}

/-- A combination of diagrams as a 2-arrow between unshifted paths. -/
def diagramArrow (hx : lam + S.quiver.pathWeight x = mu) (hy : lam + S.quiver.pathWeight y = mu)
    (a : S.quiver.DiagramAlgebra k) (ha : a ∈ S.quiver.diagrams k x y) :
    (⟨x, hx, 0⟩ : S.ShiftedPath lam mu) ⟶ ⟨y, hy, 0⟩ :=
  ShiftedPath.homMk a (mem_homogeneousDiagrams_of_subsingleton ha)

variable {hx : lam + S.quiver.pathWeight x = mu} {hy : lam + S.quiver.pathWeight y = mu}
  {hz : lam + S.quiver.pathWeight z = mu}

lemma diagramArrow_congr {a b : S.quiver.DiagramAlgebra k} {ha : a ∈ S.quiver.diagrams k x y}
    {hb : b ∈ S.quiver.diagrams k x y} (h : S.Congr lam x y a b) :
    diagramArrow hx hy a ha = diagramArrow hx hy b hb :=
  ShiftedPath.homMk_eq _ _ h

lemma diagramArrow_comp {a b : S.quiver.DiagramAlgebra k} {ha : a ∈ S.quiver.diagrams k x y}
    {hb : b ∈ S.quiver.diagrams k y z} :
    diagramArrow hx hy a ha ≫ diagramArrow hy hz b hb =
      diagramArrow hx hz (a * b) (mul_mem_diagrams ha hb) :=
  rfl

/-- The summand of a path cut out by an idempotent combination of diagrams. -/
def diagramSummand (hx : lam + S.quiver.pathWeight x = mu) (e : S.quiver.DiagramAlgebra k)
    (he : e ∈ S.quiver.diagrams k x x) (hee : S.Congr lam x x (e * e) e) :
    Completion S lam mu :=
  pathSummand (diagramArrow hx hx e he) (diagramArrow_comp.trans (diagramArrow_congr hee))

variable {e f g : S.quiver.DiagramAlgebra k}
  {he : e ∈ S.quiver.diagrams k x x} {hee : S.Congr lam x x (e * e) e}
  {hf : f ∈ S.quiver.diagrams k y y} {hff : S.Congr lam y y (f * f) f}
  {hg : g ∈ S.quiver.diagrams k z z} {hgg : S.Congr lam z z (g * g) g}

/-- The morphism of summands given by a combination of diagrams that the idempotents fix. -/
def diagramHom (a : S.quiver.DiagramAlgebra k) (ha : a ∈ S.quiver.diagrams k x y)
    (hea : S.Congr lam x y (e * a) a) (haf : S.Congr lam x y (a * f) a) :
    diagramSummand hx e he hee ⟶ diagramSummand hy f hf hff :=
  pathSummandHom (diagramArrow hx hy a ha) (diagramArrow_comp.trans (diagramArrow_congr hea))
    (diagramArrow_comp.trans (diagramArrow_congr haf))

lemma diagramHom_congr {a b : S.quiver.DiagramAlgebra k} {ha : a ∈ S.quiver.diagrams k x y}
    {hb : b ∈ S.quiver.diagrams k x y} {hea : S.Congr lam x y (e * a) a}
    {haf : S.Congr lam x y (a * f) a} {heb : S.Congr lam x y (e * b) b}
    {hbf : S.Congr lam x y (b * f) b} (h : S.Congr lam x y a b) :
    (diagramHom a ha hea haf : diagramSummand hx e he hee ⟶ diagramSummand hy f hf hff) =
      diagramHom b hb heb hbf :=
  Karoubi.hom_ext _ _ (congrArg (Mat_.embedding _).map (diagramArrow_congr (ha := ha) (hb := hb) h))

lemma diagramHom_comp {a b : S.quiver.DiagramAlgebra k} {ha : a ∈ S.quiver.diagrams k x y}
    {hb : b ∈ S.quiver.diagrams k y z} {hea : S.Congr lam x y (e * a) a}
    {haf : S.Congr lam x y (a * f) a} {hfb : S.Congr lam y z (f * b) b}
    {hbg : S.Congr lam y z (b * g) b} :
    (diagramHom a ha hea haf : diagramSummand hx e he hee ⟶ diagramSummand hy f hf hff) ≫
        (diagramHom b hb hfb hbg : diagramSummand hy f hf hff ⟶ diagramSummand hz g hg hgg) =
      diagramHom (a * b) (mul_mem_diagrams ha hb)
        (by rw [← mul_assoc]; exact hea.mul_right hb)
        (by rw [mul_assoc]; exact hbg.mul_left ha) :=
  Karoubi.hom_ext _ _ (((Mat_.embedding _).map_comp _ _).symm.trans rfl)

lemma diagramHom_self : (diagramHom e he hee hee :
    diagramSummand hx e he hee ⟶ diagramSummand hx e he hee) = 𝟙 _ :=
  Karoubi.hom_ext _ _ rfl

lemma diagramHom_zero :
    (diagramHom 0 (zero_mem _) (Congr.of_eq (mul_zero _)) (Congr.of_eq (zero_mul _)) :
      diagramSummand hx e he hee ⟶ diagramSummand hy f hf hff) = 0 :=
  Karoubi.hom_ext _ _ ((congrArg (Mat_.embedding _).map
    (show diagramArrow hx hy (0 : S.quiver.DiagramAlgebra k) (zero_mem _) = 0 from
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.zero_mem _))).trans (Functor.map_zero _ _ _))

lemma diagramHom_add {a b : S.quiver.DiagramAlgebra k} {ha : a ∈ S.quiver.diagrams k x y}
    {hb : b ∈ S.quiver.diagrams k x y} {hea : S.Congr lam x y (e * a) a}
    {haf : S.Congr lam x y (a * f) a} {heb : S.Congr lam x y (e * b) b}
    {hbf : S.Congr lam x y (b * f) b} :
    (diagramHom a ha hea haf : diagramSummand hx e he hee ⟶ diagramSummand hy f hf hff) +
        diagramHom b hb heb hbf =
      diagramHom (a + b) (add_mem ha hb) (by rw [mul_add]; exact hea.add heb)
        (by rw [add_mul]; exact haf.add hbf) :=
  Karoubi.hom_ext _ _ (((Mat_.embedding _).map_add (f := diagramArrow hx hy a ha)
    (g := diagramArrow hx hy b hb)).symm.trans rfl)

lemma diagramHom_sum {ι : Type*} (s : Finset ι) {a : ι → S.quiver.DiagramAlgebra k}
    {ha : ∀ r, a r ∈ S.quiver.diagrams k x y} {hea : ∀ r, S.Congr lam x y (e * a r) (a r)}
    {haf : ∀ r, S.Congr lam x y (a r * f) (a r)} {b : S.quiver.DiagramAlgebra k}
    {hb : b ∈ S.quiver.diagrams k x y} {heb : S.Congr lam x y (e * b) b}
    {hbf : S.Congr lam x y (b * f) b} (h : S.Congr lam x y (∑ r ∈ s, a r) b) :
    ∑ r ∈ s, (diagramHom (a r) (ha r) (hea r) (haf r) :
        diagramSummand hx e he hee ⟶ diagramSummand hy f hf hff) = diagramHom b hb heb hbf := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty =>
    rw [Finset.sum_empty, ← diagramHom_zero]
    exact diagramHom_congr (by simpa using h)
  | insert r s hr ih =>
    rw [Finset.sum_insert hr] at h ⊢
    rw [ih (b := ∑ r ∈ s, a r) (hb := sum_mem fun r _ => ha r)
      (heb := by
        show _ - _ ∈ _
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact sum_mem fun r _ => hea r)
      (hbf := by
        show _ - _ ∈ _
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact sum_mem fun r _ => haf r) (Congr.refl _), diagramHom_add]
    exact diagramHom_congr h

/-- Congruent idempotents on one path cut out one class. -/
lemma of_diagramSummand_congr {x' : List L} {hx' : lam + S.quiver.pathWeight x' = mu}
    {e' : S.quiver.DiagramAlgebra k} {he' : e' ∈ S.quiver.diagrams k x' x'}
    {hee' : S.Congr lam x' x' (e' * e') e'} (hxx : x = x') (h : S.Congr lam x x e e') :
    K0.of (diagramSummand hx e he hee) = K0.of (diagramSummand hx' e' he' hee') := by
  subst hxx
  refine congrArg K0.of ?_
  simp only [diagramSummand]
  congr 1
  exact diagramArrow_congr h

variable {u v : List L} {hu : mu + S.quiver.pathWeight u = nu}
  {hv : lam + S.quiver.pathWeight v = mu}
  {a : S.quiver.DiagramAlgebra k} {ha : a ∈ S.quiver.diagrams k u u}
  {haa : S.Congr mu u u (a * a) a}
  {b : S.quiver.DiagramAlgebra k} {hb : b ∈ S.quiver.diagrams k v v}
  {hbb : S.Congr lam v v (b * b) b}

omit [Subsingleton Γ] in
include hu hv in
lemma pathWeight_append_eq : lam + S.quiver.pathWeight (u ++ v) = nu := by
  rw [GradedTwoQuiver.pathWeight_append, ← hu, ← hv]
  abel

omit [Subsingleton Γ] in
include ha hb in
lemma juxtapose_mem_diagrams :
    S.quiver.whisker k [] v a * S.quiver.whisker k u [] b ∈
      S.quiver.diagrams k (u ++ v) (u ++ v) :=
  mul_mem_diagrams (by simpa using whisker_mem_diagrams [] v ha)
    (by simpa using whisker_mem_diagrams u [] hb)

omit [Subsingleton Γ] in
include hv ha hb haa hbb in
lemma congr_juxtapose_idem :
    S.Congr lam (u ++ v) (u ++ v)
      (S.quiver.whisker k [] v a * S.quiver.whisker k u [] b *
        (S.quiver.whisker k [] v a * S.quiver.whisker k u [] b))
      (S.quiver.whisker k [] v a * S.quiver.whisker k u [] b) := by
  have ha' : S.quiver.whisker k [] v a ∈ S.quiver.diagrams k (u ++ v) (u ++ v) := by
    simpa using whisker_mem_diagrams [] v ha
  have hb' : S.quiver.whisker k u [] b ∈ S.quiver.diagrams k (u ++ v) (u ++ v) := by
    simpa using whisker_mem_diagrams u [] hb
  have hswap : S.Congr lam (u ++ v) (u ++ v)
      (S.quiver.whisker k u [] b * S.quiver.whisker k [] v a)
      (S.quiver.whisker k [] v a * S.quiver.whisker k u [] b) :=
    Congr.symm (interchange lam ha hb)
  subst hv
  have hbb0 : S.Congr (lam + S.quiver.pathWeight ([] : List L)) v v (b * b) b := by
    rw [GradedTwoQuiver.pathWeight_nil, add_zero]
    exact hbb
  have haa' := haa.whisker (lam := lam) [] v
  have hbb' := hbb0.whisker (lam := lam) u []
  simp only [List.nil_append] at haa'
  simp only [List.append_nil] at hbb'
  have h1 := (hswap.mul_right hb').mul_left ha'
  rw [map_mul] at haa' hbb'
  have h2 := (haa'.mul_right hb').mul_right hb'
  have h3 := hbb'.mul_left ha'
  simp only [mul_assoc] at h1 h2 h3 ⊢
  exact h1.trans (h2.trans h3)

omit [Subsingleton Γ] in
/-- A composite of summands of paths is a summand of the concatenated path. -/
lemma of_hcomp_pathSummand {M : S.ShiftedPath mu nu} {N : S.ShiftedPath lam mu} {p : M ⟶ M}
    {q : N ⟶ N} (hp : p ≫ p = p) (hq : q ≫ q = q) :
    K0.of (Completion.hcomp (pathSummand p hp) (pathSummand q hq)) =
      K0.of (pathSummand (ShiftedPath.hcompHom p q)
        (by rw [← ShiftedPath.hcompHom_comp, hp, hq])) :=
  SplitK0.of_eq_of_iso (Mat_.karoubiReindexEqIso (Equiv.punitProd _) (fun _ => rfl)
    fun _ _ => HEq.rfl)

omit [Subsingleton Γ] in
/-- Equal shifted paths with equal diagrams cut out one class. -/
lemma of_pathSummand_homMk {M N : S.ShiftedPath lam mu} (h : M = N)
    {a : S.quiver.DiagramAlgebra k}
    {hM : a ∈ S.quiver.homogeneousDiagrams k lam M.path M.path (M.shift - M.shift)}
    {hN : a ∈ S.quiver.homogeneousDiagrams k lam N.path N.path (N.shift - N.shift)}
    {hMM : ShiftedPath.homMk a hM ≫ ShiftedPath.homMk a hM = ShiftedPath.homMk (M := M) a hM}
    {hNN : ShiftedPath.homMk a hN ≫ ShiftedPath.homMk a hN = ShiftedPath.homMk (M := N) a hN} :
    K0.of (pathSummand (ShiftedPath.homMk a hM) hMM) =
      K0.of (pathSummand (ShiftedPath.homMk a hN) hNN) := by
  subst h
  rfl

/-- The composite of two summands is cut out by the juxtaposed idempotents. -/
theorem of_hcomp_diagramSummand :
    K0.of (Completion.hcomp (diagramSummand hu a ha haa) (diagramSummand hv b hb hbb)) =
      K0.of (diagramSummand (pathWeight_append_eq (hu := hu) (hv := hv))
        (S.quiver.whisker k [] v a * S.quiver.whisker k u [] b)
        (juxtapose_mem_diagrams (ha := ha) (hb := hb))
        (congr_juxtapose_idem (hv := hv) (ha := ha) (haa := haa) (hb := hb) (hbb := hbb))) :=
  (of_hcomp_pathSummand _ _).trans (of_pathSummand_homMk
    (M := ShiftedPath.hcomp (⟨u, hu, 0⟩ : S.ShiftedPath mu nu) ⟨v, hv, 0⟩)
    (N := ⟨u ++ v, pathWeight_append_eq (hu := hu) (hv := hv), 0⟩)
    (a := S.quiver.whisker k [] v a * S.quiver.whisker k u [] b)
    (hM := horizontal_mem hv (by simp [ShiftedPath.hcomp])
      (mem_homogeneousDiagrams_of_subsingleton (n := 0) ha)
      (mem_homogeneousDiagrams_of_subsingleton (n := 0) hb))
    (ShiftedPath.ext' rfl (add_zero _)))

end TwoPresentation

end Canon

end
