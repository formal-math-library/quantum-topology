import Canon.AlgebraicTopology.Spectrum.Diagram.Stable
import Canon.Lemmas.Topology.WeakHomotopyEquivComponents
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Prespectra as diagram spectra over the natural numbers

For the domain category `N`, the discrete monoidal category of natural numbers, with the sphere
monoid `n ↦ (ℝⁿ)⁺` and juxtaposition of coordinates as product, a sequence of based spaces `Xₙ`
with based maps `Xₙ ∧ S¹ → Xₙ₊₁` gives a `D`-spectrum, the action of `(ℝᵉ)⁺` being the iterate
of the given maps.
-/

open CategoryTheory MonoidalCategory Limits KTop KTopStar Topology OnePoint DiagramSpectra

noncomputable section

namespace DiagramSpectraModels

/-- Juxtaposition of coordinates `(ℝᵐ)⁺ × (ℝⁿ)⁺ → (ℝᵐ⁺ⁿ)⁺`, infinite if either point is. -/
def appendPt {m n : ℕ} (p : OnePoint (Fin m → ℝ) × OnePoint (Fin n → ℝ)) :
    OnePoint (Fin (m + n) → ℝ) :=
  p.1.elim ∞ fun v => p.2.elim ∞ fun w => ((Fin.append v w : Fin (m + n) → ℝ) : OnePoint _)

/-- Juxtaposition is continuous. -/
theorem continuous_appendPt {m n : ℕ} : Continuous (appendPt (m := m) (n := n)) := by
  rw [continuous_def]
  intro U hU
  let h := Fin.appendHomeomorph (X := ℝ) m n
  let c : (Fin m → ℝ) × (Fin n → ℝ) → OnePoint (Fin m → ℝ) × OnePoint (Fin n → ℝ) :=
    fun q => ((q.1 : OnePoint _), (q.2 : OnePoint _))
  have hc : Continuous c := (continuous_coe.comp continuous_fst).prodMk
    (continuous_coe.comp continuous_snd)
  have hco : IsOpenMap c :=
    (isOpenEmbedding_coe.isOpenMap).prodMap isOpenEmbedding_coe.isOpenMap
  have hval : ∀ q, appendPt (c q) = ((h q : Fin (m + n) → ℝ) : OnePoint _) := fun q => rfl
  by_cases hinf : ∞ ∈ U
  · have hK := ((isOpen_iff_of_mem' hinf).1 hU).1
    have hcpl : (appendPt ⁻¹' U)ᶜ =
        c '' (h ⁻¹' (((↑) : (Fin (m + n) → ℝ) → OnePoint _) ⁻¹' U)ᶜ) := by
      ext ⟨p, q⟩
      constructor
      · intro hpq
        induction p using OnePoint.rec with
        | infty => exact absurd hinf hpq
        | coe v =>
          induction q using OnePoint.rec with
          | infty => exact absurd hinf hpq
          | coe w => exact ⟨(v, w), hpq, rfl⟩
      · rintro ⟨z, hz, hzc⟩
        rw [← hzc]
        intro hmem
        rw [Set.mem_preimage, hval z] at hmem
        exact hz hmem
    exact isClosed_compl_iff.1 (hcpl ▸ ((h.isCompact_preimage.2 hK).image hc).isClosed)
  · have heq : appendPt ⁻¹' U = c '' (h ⁻¹' (((↑) : (Fin (m + n) → ℝ) → OnePoint _) ⁻¹' U)) := by
      ext ⟨p, q⟩
      constructor
      · intro hpq
        induction p using OnePoint.rec with
        | infty => exact absurd hpq hinf
        | coe v =>
          induction q using OnePoint.rec with
          | infty => exact absurd hpq hinf
          | coe w => exact ⟨(v, w), hpq, rfl⟩
      · rintro ⟨z, hz, hzc⟩
        rw [← hzc, Set.mem_preimage, hval z]
        exact hz
    rw [heq]
    exact hco _ ((hU.preimage continuous_coe).preimage h.continuous)

/-- Juxtaposition with infinity on the right is infinity. -/
theorem appendPt_infty_right {m n : ℕ} (p : OnePoint (Fin m → ℝ)) :
    appendPt (n := n) (p, ∞) = ∞ := by
  induction p using OnePoint.rec <;> rfl

/-- The `n`-sphere `(ℝⁿ)⁺`, based at infinity. -/
abbrev sphereObj (n : ℕ) : TObj.{0} :=
  ⟨ofPt (kify (OnePoint (Fin n → ℝ))) (toK ∞), isWH_kify_of_t2 ∞⟩

/-- The comparison of spaces of a sequence at equal indices. -/
abbrev castHom (X : ℕ → TObj.{0}) {a b : ℕ} (h : a = b) : X a ⟶ X b :=
  eqToHom (congrArg X h)

/-- The functor of a sequence sends a morphism to the comparison map. -/
theorem functor_map_eq (X : ℕ → TObj.{0}) {d e : Discrete ℕ} (f : d ⟶ e) :
    (Discrete.functor X).map f = castHom X (Discrete.eq_of_hom f) := by
  obtain ⟨d⟩ := d
  obtain ⟨e⟩ := e
  obtain rfl : d = e := Discrete.eq_of_hom f
  rw [Subsingleton.elim f (𝟙 _), (Discrete.functor X).map_id]
  rfl

/-- The comparison at a trivial equality is the identity. -/
theorem pointMap_castHom_self (X : ℕ → TObj.{0}) {a : ℕ} (h : a = a) (x : (X a).obj.right) :
    pointMap (castHom X h) x = x :=
  rfl

/-- The comparison of spheres permutes no coordinates. -/
theorem pointMap_castHom_sphereObj {a b : ℕ} (h : a = b) (v : Fin a → ℝ) :
    pointMap (castHom sphereObj h) (toK ((v : Fin a → ℝ) : OnePoint (Fin a → ℝ))) =
      toK ((v ∘ Fin.cast h.symm : Fin b → ℝ) : OnePoint (Fin b → ℝ)) := by
  subst h
  rfl

/-- The morphism sets of `N`, with the discrete topology. -/
@[instance_reducible]
def homTopology (d e : Discrete ℕ) : TopologicalSpace (d ⟶ e) :=
  ⊥

attribute [local instance] homTopology

/-- Every functor on `N` is continuous and based. -/
theorem isDSpace_functor (X : Discrete ℕ ⥤ TObj.{0}) : IsDSpace X := by
  constructor
  · intro d e
    rcases isEmpty_or_nonempty (d ⟶ e) with hde | ⟨⟨f⟩⟩
    · exact continuous_iff_continuousAt.2 fun p => isEmptyElim (fromK (T := _ × _) p).1
    · have h : (fun p : kify ((d ⟶ e) × (X.obj d).obj.right) =>
          pointMap (X.map (fromK (T := (d ⟶ e) × (X.obj d).obj.right) p).1)
            (fromK (T := (d ⟶ e) × (X.obj d).obj.right) p).2) =
          fun p => pointMap (X.map f) (fromK (T := (d ⟶ e) × (X.obj d).obj.right) p).2 :=
        funext fun p => by rw [Subsingleton.elim (fromK (T := (d ⟶ e) × _) p).1 f]
      rw [h]
      exact (X.map f).hom.right.hom.hom.continuous.comp
        (continuous_snd.comp WithGeneratedByTopology.continuous_equiv)
  · intro z hz
    have h : z.as = z.as + 1 := Discrete.eq_of_hom (hz.to_ ⟨z.as + 1⟩)
    omega

/-- The product `(ℝᵐ)⁺ ∧ (ℝⁿ)⁺ → (ℝᵐ⁺ⁿ)⁺`. -/
def sphereMul (m n : ℕ) : smash (sphereObj m).obj (sphereObj n).obj ⟶ (sphereObj (m + n)).obj :=
  bmk (smashLift (fun a b => toK (appendPt (fromK a, fromK b))) (toK ∞) (fun _ => rfl)
      (fun a => congrArg toK (appendPt_infty_right (fromK a))))
    (continuous_quot_lift _ (continuous_toK_comp
      (A := Pr (sphereObj m).obj.right (sphereObj n).obj.right)
      (T := OnePoint (Fin (m + n) → ℝ))
      (fun z => appendPt (fromK (fromP z).1, fromK (fromP z).2))
      (continuous_appendPt.comp
        (((WithGeneratedByTopology.continuous_equiv (X := KTest.{0})
              (Y := OnePoint (Fin m → ℝ))).comp
            (pfst (sphereObj m).obj.right (sphereObj n).obj.right).hom.hom.continuous).prodMk
          ((WithGeneratedByTopology.continuous_equiv (X := KTest.{0})
              (Y := OnePoint (Fin n → ℝ))).comp
            (psnd (sphereObj m).obj.right (sphereObj n).obj.right).hom.hom.continuous)))))
    rfl

/-- The unit `S⁰ → (ℝ⁰)⁺`. -/
def sphereUnit : S0 ⟶ (sphereObj 0).obj :=
  bmk (fun s => toK (OnePoint.map (fun _ => (Fin.elim0 : Fin 0 → ℝ)) (fromK s)))
    (continuous_toK_comp (A := (S0 : KTopStar.Obj.{0}).right) (T := OnePoint (Fin 0 → ℝ)) _ (by
      have : DiscreteTopology (OnePoint PUnit.{1}) := discreteTopology_of_subsingleton
      exact continuous_of_discreteTopology.comp WithGeneratedByTopology.continuous_equiv))
    rfl

/-- The sphere monoid over `N`. -/
def sphereMonoid : DMonoid (Discrete ℕ) where
  space := Discrete.functor sphereObj
  isDSpace := isDSpace_functor _
  unit := sphereUnit
  mul d e := sphereMul d.as e.as
  mul_natural {d d' e e'} f g a b := by
    obtain ⟨d⟩ := d
    obtain ⟨d'⟩ := d'
    obtain ⟨e⟩ := e
    obtain ⟨e'⟩ := e'
    obtain rfl : d = d' := Discrete.eq_of_hom f
    obtain rfl : e = e' := Discrete.eq_of_hom g
    rw [functor_map_eq, functor_map_eq, functor_map_eq]
    rfl
  one_mul d a := by
    obtain ⟨n⟩ := d
    obtain ⟨p, rfl⟩ : ∃ p, toK p = a := ⟨fromK a, rfl⟩
    rw [functor_map_eq]
    induction p using OnePoint.rec with
    | infty => exact ap_base (castHom sphereObj _).hom
    | coe v =>
      refine (pointMap_castHom_sphereObj (Nat.zero_add n) (Fin.append Fin.elim0 v)).trans ?_
      rw [Fin.elim0_append]
      rfl
  mul_one d a := by
    obtain ⟨n⟩ := d
    obtain ⟨p, rfl⟩ : ∃ p, toK p = a := ⟨fromK a, rfl⟩
    rw [functor_map_eq]
    induction p using OnePoint.rec with
    | infty => exact ap_base (castHom sphereObj _).hom
    | coe v =>
      refine (pointMap_castHom_sphereObj (Nat.add_zero n) (Fin.append v Fin.elim0)).trans ?_
      rw [Fin.append_elim0]
      rfl
  mul_assoc d e f a b c := by
    obtain ⟨l⟩ := d
    obtain ⟨m⟩ := e
    obtain ⟨n⟩ := f
    obtain ⟨p, rfl⟩ : ∃ p, toK p = a := ⟨fromK a, rfl⟩
    obtain ⟨q, rfl⟩ : ∃ q, toK q = b := ⟨fromK b, rfl⟩
    obtain ⟨r, rfl⟩ : ∃ r, toK r = c := ⟨fromK c, rfl⟩
    rw [functor_map_eq]
    induction p using OnePoint.rec with
    | infty => exact ap_base (castHom sphereObj _).hom
    | coe u =>
      induction q using OnePoint.rec with
      | infty => exact ap_base (castHom sphereObj _).hom
      | coe v =>
        induction r using OnePoint.rec with
        | infty => exact ap_base (castHom sphereObj _).hom
        | coe w =>
          refine (pointMap_castHom_sphereObj (Nat.add_assoc l m n)
            (Fin.append (Fin.append u v) w)).trans ?_
          rw [Fin.append_assoc]
          rfl

/-- The identification of `(ℝ¹)⁺` with the circle. -/
abbrev theta : sphereMonoid.space.obj ((𝟭 (Discrete ℕ)).obj ⟨1⟩) ≅ circle :=
  Iso.refl _

/-- A sequence of based spaces with based maps `Xₙ ∧ S¹ → Xₙ₊₁`. -/
structure Seq where
  /-- The spaces. -/
  X : ℕ → TObj.{0}
  /-- The structure maps, on pairs. -/
  s : ∀ n, C((X n).obj.right × OnePoint (Fin 1 → ℝ), (X (n + 1)).obj.right)
  /-- They send the base point to the base point. -/
  s_base : ∀ n v, s n (base (X n).obj, v) = base (X (n + 1)).obj
  /-- They send infinity to the base point. -/
  s_infty : ∀ n x, s n (x, ∞) = base (X (n + 1)).obj

namespace Seq

variable (P : Seq)

/-- The iterated structure map at a finite point. -/
def iter : ∀ (d e : ℕ), (Fin e → ℝ) → (P.X d).obj.right → (P.X (d + e)).obj.right
  | _, 0, _, x => x
  | d, e + 1, v, x =>
    P.s (d + e) (iter d e (Fin.init v) x, ((fun _ => v (Fin.last e) : Fin 1 → ℝ) : OnePoint _))

/-- Iterated structure maps send the base point to the base point. -/
theorem iter_base : ∀ (d e : ℕ) (v : Fin e → ℝ),
    P.iter d e v (base (P.X d).obj) = base (P.X (d + e)).obj
  | _, 0, _ => rfl
  | d, e + 1, v => by
    change P.s (d + e) (P.iter d e (Fin.init v) (base (P.X d).obj), _) = _
    rw [iter_base]
    exact P.s_base _ _

/-- The action of `(ℝᵉ)⁺`. -/
def act (d e : ℕ) (p : (P.X d).obj.right × OnePoint (Fin e → ℝ)) : (P.X (d + e)).obj.right :=
  p.2.elim (base (P.X (d + e)).obj) fun v => P.iter d e v p.1

/-- The action at the base point is the base point. -/
theorem act_base (d e : ℕ) (p : OnePoint (Fin e → ℝ)) :
    P.act d e (base (P.X d).obj, p) = base (P.X (d + e)).obj := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe v => exact P.iter_base d e v

/-- The action commutes with juxtaposition of one more coordinate. -/
theorem act_appendPt (d e : ℕ) (x : (P.X d).obj.right) (a : OnePoint (Fin e → ℝ))
    (b : OnePoint (Fin 1 → ℝ)) :
    P.act d (e + 1) (x, appendPt (a, b)) = P.s (d + e) (P.act d e (x, a), b) := by
  induction a using OnePoint.rec with
  | infty => exact (P.s_base _ _).symm
  | coe v =>
    induction b using OnePoint.rec with
    | infty => exact (P.s_infty _ _).symm
    | coe w =>
      change P.s (d + e) (P.iter d e (Fin.init (Fin.append v w)) x, _) = _
      have h1 : Fin.init (Fin.append v w) = v := funext fun i => Fin.append_left v w i
      have h2 : (fun _ => Fin.append v w (Fin.last e) : Fin 1 → ℝ) = w := funext fun i => by
        rw [Subsingleton.elim i 0]
        exact Fin.append_right v w 0
      rw [h1, h2]
      rfl

/-- The action is continuous on the product. -/
theorem continuous_act (d : ℕ) : ∀ e, Continuous (P.act d e) := by
  intro e
  induction e with
  | zero =>
    have : DiscreteTopology (OnePoint (Fin 0 → ℝ)) := discreteTopology_of_subsingleton
    refine continuous_prod_of_discrete_right.2 fun a => ?_
    induction a using OnePoint.rec with
    | infty => exact continuous_const
    | coe v => exact continuous_id
  | succ e ih =>
    let q : (P.X d).obj.right × (OnePoint (Fin e → ℝ) × OnePoint (Fin 1 → ℝ)) →
        (P.X d).obj.right × OnePoint (Fin (e + 1) → ℝ) := Prod.map id appendPt
    have hs : Function.Surjective q := Function.surjective_id.prodMap fun p => by
      induction p using OnePoint.rec with
      | infty => exact ⟨(∞, ∞), rfl⟩
      | coe v =>
        refine ⟨(((Fin.init v : Fin e → ℝ) : OnePoint _),
          ((fun _ => v (Fin.last e) : Fin 1 → ℝ) : OnePoint _)), ?_⟩
        change ((Fin.append (Fin.init v) (fun _ => v (Fin.last e) : Fin 1 → ℝ) : Fin (e + 1) → ℝ) :
          OnePoint (Fin (e + 1) → ℝ)) = (v : OnePoint (Fin (e + 1) → ℝ))
        refine congrArg OnePoint.some (funext fun i => ?_)
        induction i using Fin.lastCases with
        | last => exact Fin.append_right (Fin.init v) _ 0
        | cast i => exact Fin.append_left (Fin.init v) _ i
    have hq : IsQuotientMap q :=
      ((isProperMap_id.prodMap continuous_appendPt.isProperMap).isClosedMap).isQuotientMap
        (continuous_id.prodMap continuous_appendPt) hs
    rw [hq.continuous_iff]
    have heq : P.act d (e + 1) ∘ q = fun p => P.s (d + e) (P.act d e (p.1, p.2.1), p.2.2) :=
      funext fun p => P.act_appendPt d e p.1 p.2.1 p.2.2
    rw [heq]
    exact (P.s (d + e)).continuous.comp
      ((ih.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))

/-- The iterated structure map of a sum. -/
theorem iter_append (d e : ℕ) (v : Fin e → ℝ) (x : (P.X d).obj.right) :
    ∀ (f : ℕ) (w : Fin f → ℝ), pointMap (castHom P.X (Nat.add_assoc d e f))
      (P.iter (d + e) f w (P.iter d e v x)) = P.iter d (e + f) (Fin.append v w) x := by
  intro f
  induction f with
  | zero =>
    intro w
    rw [Subsingleton.elim w Fin.elim0, Fin.append_elim0]
    rfl
  | succ f ih =>
    intro w
    have hcast : ∀ {a b : ℕ} (h : a = b) (h' : a + 1 = b + 1) (y : (P.X a).obj.right)
        (t : OnePoint (Fin 1 → ℝ)), pointMap (castHom P.X h') (P.s a (y, t)) =
          P.s b (pointMap (castHom P.X h) y, t) := by
      intro a b h h' y t
      subst h
      rfl
    refine (hcast (Nat.add_assoc d e f) _ _ _).trans ?_
    rw [ih]
    change _ = P.s (d + (e + f))
      (P.iter d (e + f) (Fin.init (n := e + f) (Fin.append v w : Fin (e + (f + 1)) → ℝ)) x, _)
    have h1 : Fin.init (n := e + f) (Fin.append v w : Fin (e + (f + 1)) → ℝ) =
        Fin.append v (Fin.init w) := funext fun i => by
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        exact Fin.append_left v w i
      | right i =>
        rw [Fin.append_right]
        exact Fin.append_right v w i.castSucc
    have h2 : Fin.append v w (Fin.last (e + f)) = w (Fin.last f) :=
      Fin.append_right v w (Fin.last f)
    rw [h1]
    exact congrArg (fun t : ℝ => P.s (d + (e + f)) (_, ((fun _ => t : Fin 1 → ℝ) : OnePoint _)))
      h2.symm

/-- The action as a map out of the smash product. -/
def σ (d e : ℕ) : smash (P.X d).obj (sphereObj e).obj ⟶ (P.X (d + e)).obj :=
  bmk (smashLift (fun x a => P.act d e (x, fromK a)) (base (P.X (d + e)).obj)
      (fun a => P.act_base d e (fromK a))
      (fun _ => rfl))
    (continuous_quot_lift _ ((P.continuous_act d e).comp
      ((pfst (P.X d).obj.right (sphereObj e).obj.right).hom.hom.continuous.prodMk
        ((WithGeneratedByTopology.continuous_equiv (X := KTest.{0})
            (Y := OnePoint (Fin e → ℝ))).comp
          (psnd (P.X d).obj.right (sphereObj e).obj.right).hom.hom.continuous))))
    rfl

/-- The `D`-spectrum of a sequence. -/
def spectrum : Spectra sphereMonoid where
  space := Discrete.functor P.X
  isDSpace := isDSpace_functor _
  σ d e := P.σ d.as e.as
  σ_natural {d d' e e'} f g x a := by
    obtain ⟨d⟩ := d
    obtain ⟨d'⟩ := d'
    obtain ⟨e⟩ := e
    obtain ⟨e'⟩ := e'
    obtain rfl : d = d' := Discrete.eq_of_hom f
    obtain rfl : e = e' := Discrete.eq_of_hom g
    rw [functor_map_eq, functor_map_eq]
    change _ = pointMap ((Discrete.functor P.X).map (f ⊗ₘ g)) _
    rw [functor_map_eq]
    rfl
  σ_one d x := by
    rw [functor_map_eq]
    rfl
  σ_assoc d e f x a b := by
    obtain ⟨d⟩ := d
    obtain ⟨e⟩ := e
    obtain ⟨f⟩ := f
    obtain ⟨p, rfl⟩ : ∃ p, toK p = a := ⟨fromK a, rfl⟩
    obtain ⟨q, rfl⟩ : ∃ q, toK q = b := ⟨fromK b, rfl⟩
    rw [functor_map_eq]
    induction q using OnePoint.rec with
    | infty =>
      refine (ap_base (castHom P.X _).hom).trans ?_
      induction p using OnePoint.rec with
      | infty => rfl
      | coe v => rfl
    | coe w =>
      induction p using OnePoint.rec with
      | infty =>
        exact (congrArg (pointMap (castHom P.X _)) (P.iter_base _ _ _)).trans
          (ap_base (castHom P.X _).hom)
      | coe v => exact P.iter_append d e v x f w

/-- The structure map of the underlying prespectrum is the given one. -/
theorem structureMap_apply (n : ℕ) (x : (P.X n).obj.right) (v : OnePoint (Fin 1 → ℝ)) :
    ap (structureMap (𝟭 _) theta P.spectrum n).right (smk x (toK v)) = P.s n (x, v) := by
  induction v using OnePoint.rec with
  | infty => exact (P.s_infty n x).symm
  | coe w =>
    have h : (fun _ => w (Fin.last 0) : Fin 1 → ℝ) = w :=
      funext fun i => congrArg w (Subsingleton.elim _ _)
    exact congrArg (fun u : Fin 1 → ℝ => P.s n (x, (u : OnePoint _))) h

/-- The adjoint structure map is the adjoint of the given one. -/
theorem adjointStructureMap_apply (n : ℕ) (x : (P.X n).obj.right) (v : OnePoint (Fin 1 → ℝ)) :
    (adjointStructureMap (𝟭 _) theta P.spectrum n x).1 v = P.s n (x, v) :=
  P.structureMap_apply n x v

end Seq

end DiagramSpectraModels
