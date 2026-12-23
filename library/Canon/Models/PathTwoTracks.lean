import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

universe u

noncomputable section

namespace PathTwoTracks

open CategoryTheory unitInterval Path.Homotopy

variable {X : Type*} [TopologicalSpace X]

/-- The path in the path space underlying the 2-track of a homotopy (as in `toTrack`). -/
def trackPath {x y : X} {p q : Path x y} (H : p.Homotopy q) : Path p q where
  toFun t := ⟨H.toContinuousMap.curry t, H.source t, H.target t⟩
  continuous_toFun := continuous_induced_rng.2 H.toContinuousMap.curry.continuous
  source' := Path.ext (funext fun s => H.apply_zero s)
  target' := Path.ext (funext fun s => H.apply_one s)

/-- Left whiskering `δ ↦ γ.trans δ` as a continuous map of path spaces. -/
def whL {x y z : X} (γ : Path x y) : C(Path y z, Path x z) :=
  ⟨fun δ => γ.trans δ, Path.continuous_trans.comp (continuous_const.prodMk continuous_id)⟩

/-- Right whiskering `γ ↦ γ.trans δ` as a continuous map of path spaces. -/
def whR {x y z : X} (δ : Path y z) : C(Path x y, Path x z) :=
  ⟨fun γ => γ.trans δ, Path.continuous_trans.comp (continuous_id.prodMk continuous_const)⟩

/-- The reparametrisation of Mathlib's `Path.Homotopy.transAssoc`. -/
def assocParam (x : I × I) : I :=
  ⟨σ (σ x.1) * x.2 + σ x.1 * transAssocReparamAux x.2,
    show (σ (σ x.1) : ℝ) • (x.2 : ℝ) + (σ x.1 : ℝ) • transAssocReparamAux x.2 ∈ I from
      convex_Icc _ _ x.2.2 (transAssocReparamAux_mem_I x.2) (by unit_interval) (by unit_interval)
        (by simp)⟩

/-- The reparametrisation of Mathlib's `Path.Homotopy.transRefl`. -/
def transReflParam (x : I × I) : I :=
  ⟨σ (σ x.1) * x.2 + σ x.1 * transReflReparamAux x.2,
    show (σ (σ x.1) : ℝ) • (x.2 : ℝ) + (σ x.1 : ℝ) • transReflReparamAux x.2 ∈ I from
      convex_Icc _ _ x.2.2 (transReflReparamAux_mem_I x.2) (by unit_interval) (by unit_interval)
        (by simp)⟩

/-- The reparametrisation `assocParam` is continuous. -/
@[fun_prop]
theorem continuous_assocParam : Continuous assocParam :=
  Continuous.subtype_mk (by fun_prop) _

/-- The reparametrisation `transReflParam` is continuous. -/
@[fun_prop]
theorem continuous_transReflParam : Continuous transReflParam :=
  Continuous.subtype_mk (by fun_prop) _

/-- `transAssoc` evaluated through its reparametrisation `assocParam`. -/
theorem transAssoc_apply' {w x y z : X} (p : Path w x) (q : Path x y) (r : Path y z) (a : I × I) :
    transAssoc p q r a = p.trans (q.trans r) (assocParam a) := rfl

/-- `transRefl` evaluated through its reparametrisation `transReflParam`. -/
theorem transRefl_apply' {x y : X} (p : Path x y) (a : I × I) :
    transRefl p a = p (transReflParam a) := rfl

/-- `reflTrans` evaluated through the reparametrisation `transReflParam`. -/
theorem reflTrans_apply' {x y : X} (p : Path x y) (a : I × I) :
    reflTrans p a = p (σ (transReflParam (a.1, σ a.2))) := rfl

/-- A continuous family of homotopies `f z ≃ g z` of paths is a homotopy `f ≃ g` of maps
into the path space. -/
def famHomotopy {Z : Type*} [TopologicalSpace Z] {a b : X} (f g : C(Z, Path a b))
    (H : ∀ z, (f z).Homotopy (g z))
    (hc : Continuous fun x : (I × Z) × I => H x.1.2 (x.1.1, x.2)) : f.Homotopy g where
  toFun x := trackPath (H x.2) x.1
  continuous_toFun := Path.continuous_uncurry_iff.1 hc
  map_zero_left z := (trackPath (H z)).source
  map_one_left z := (trackPath (H z)).target

/-- The class of a path as a morphism of the fundamental groupoid. -/
abbrev cls {Z : Type*} [TopologicalSpace Z] {p q : Z} (M : Path p q) :
    (⟨p⟩ : FundamentalGroupoid Z) ⟶ ⟨q⟩ :=
  ⟦M⟧

/-- The naturality square of the 2-tracks of a homotopy of maps. -/
theorem natSq {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W] {f g : C(Z, W)}
    (H : f.Homotopy g) {p q : Z} (M : Path p q) :
    cls (M.map f.continuous) ≫ cls (H.evalAt q) = cls (H.evalAt p) ≫ cls (M.map g.continuous) :=
  Quotient.sound (Path.Homotopic.map_trans_evalAt H M)

/-- The homotopy `γ ↦ refl.trans γ ≃ γ` on the path space (the left unitors). -/
def reflTransFam (x y : X) : (whL (Path.refl x)).Homotopy (ContinuousMap.id (Path x y)) :=
  famHomotopy _ _ (fun γ => reflTrans γ) (by
    show Continuous fun a : (I × Path x y) × I => a.1.2 (σ (transReflParam (a.1.1, σ a.2)))
    fun_prop)

/-- The homotopy `γ ↦ γ.trans refl ≃ γ` on the path space (the right unitors). -/
def transReflFam (x y : X) : (whR (Path.refl y)).Homotopy (ContinuousMap.id (Path x y)) :=
  famHomotopy _ _ (fun γ => transRefl γ) (by
    show Continuous fun a : (I × Path x y) × I => a.1.2 (transReflParam (a.1.1, a.2))
    fun_prop)

/-- The associator homotopy, natural in the third path. -/
def assocFam₃ {w x y z : X} (γ : Path w x) (δ : Path x y) :
    (whL (z := z) (γ.trans δ)).Homotopy ((whL γ).comp (whL δ)) :=
  famHomotopy _ _ (fun ε => transAssoc γ δ ε) (by
    show Continuous fun a : (I × Path y z) × I => ((whL γ).comp (whL δ)) a.1.2
      (assocParam (a.1.1, a.2))
    fun_prop)

/-- The associator homotopy, natural in the second path. -/
def assocFam₂ {w x y z : X} (γ : Path w x) (ε : Path y z) :
    ((whR ε).comp (whL γ)).Homotopy ((whL γ).comp (whR (x := x) ε)) :=
  famHomotopy _ _ (fun δ => transAssoc γ δ ε) (by
    show Continuous fun a : (I × Path x y) × I => ((whL γ).comp (whR ε)) a.1.2
      (assocParam (a.1.1, a.2))
    fun_prop)

/-- The associator homotopy, natural in the first path. -/
def assocFam₁ {w x y z : X} (δ : Path x y) (ε : Path y z) :
    ((whR ε).comp (whR (x := w) δ)).Homotopy (whR (δ.trans ε)) :=
  famHomotopy _ _ (fun γ => transAssoc γ δ ε) (by
    show Continuous fun a : (I × Path w x) × I => (whR (δ.trans ε)) a.1.2
      (assocParam (a.1.1, a.2))
    fun_prop)

/-- A path `M : γ → γ'` of paths gives the homotopy `γ.trans - ≃ γ'.trans -`. -/
def whLFam {x y z : X} {γ γ' : Path x y} (M : Path γ γ') :
    (whL (z := z) γ).Homotopy (whL γ') where
  toFun a := (M a.1).trans a.2
  continuous_toFun := Path.continuous_trans.comp (M.continuous.prodMap continuous_id)
  map_zero_left δ := by simp [whL]
  map_one_left δ := by simp [whL]

/-- Two paths of paths in the interval with the same ends are homotopic (the path
spaces of `I` are convex). -/
theorem homotopic_unitInterval {a b : I} {A B : Path a b} (P Q : Path A B) : P.Homotopic Q :=
  ⟨{ toFun := fun u => ⟨⟨fun s => ⟨σ u.1 * P u.2 s + u.1 * Q u.2 s,
        show (σ u.1 : ℝ) • (P u.2 s : ℝ) + (u.1 : ℝ) • (Q u.2 s : ℝ) ∈ I from
          convex_Icc _ _ (P u.2 s).2 (Q u.2 s).2 (by unit_interval) (by unit_interval)
            (by simp)⟩, Continuous.subtype_mk (by fun_prop) _⟩,
        Subtype.ext (by simp only [Path.source, coe_symm_eq]; ring),
        Subtype.ext (by simp only [Path.target, coe_symm_eq]; ring)⟩
     continuous_toFun := Path.continuous_uncurry_iff.1 (Continuous.subtype_mk (by fun_prop) _)
     map_zero_left := fun t => Path.ext (funext fun s => Subtype.ext (by simp))
     map_one_left := fun t => Path.ext (funext fun s => Subtype.ext (by simp))
     prop' := fun u t ht => by
       rcases ht with rfl | ht
       · exact Path.ext (funext fun s => Subtype.ext (by
           simp only [coe_symm_eq]; simp; ring))
       · rw [Set.mem_singleton_iff] at ht
         subst ht
         exact Path.ext (funext fun s => Subtype.ext (by
           simp only [coe_symm_eq]; simp; ring)) }⟩

/-- If two paths of paths in `Y` are homotopic, so are their images under a continuous
`Γ : Y → X`, read pointwise. -/
theorem homotopic_of_rel {Y : Type*} [TopologicalSpace Y] {Γ : Y → X} (hΓ : Continuous Γ)
    {a b : Y} {A B : Path a b} {P Q : Path A B} (h : P.Homotopic Q) {a' b' : X}
    {A' B' : Path a' b'} (P' Q' : Path A' B') (hP : ∀ t s, P' t s = Γ (P t s))
    (hQ : ∀ t s, Q' t s = Γ (Q t s)) : P'.Homotopic Q' := by
  obtain ⟨H⟩ := h
  have h0 : Γ a = a' := by
    have := hP 0 0
    rw [P'.source, P.source, A'.source, A.source] at this
    exact this.symm
  have h1 : Γ b = b' := by
    have := hP 0 1
    rw [P'.source, P.source, A'.target, A.target] at this
    exact this.symm
  exact ⟨{
    toFun := fun u => ⟨⟨fun s => Γ (H u s), hΓ.comp (H u).continuous⟩,
      by simp [h0], by simp [h1]⟩
    continuous_toFun := Path.continuous_uncurry_iff.1
      (show Continuous fun x : (I × I) × I => Γ (H x.1 x.2) by fun_prop)
    map_zero_left := fun t => Path.ext (funext fun s => by
      show Γ (H (0, t) s) = P' t s
      rw [H.apply_zero]
      exact (hP t s).symm)
    map_one_left := fun t => Path.ext (funext fun s => by
      show Γ (H (1, t) s) = Q' t s
      rw [H.apply_one]
      exact (hQ t s).symm)
    prop' := fun u t ht => Path.ext (funext fun s => by
      show Γ (H (u, t) s) = P' t s
      rw [H.eq_fst u ht]
      exact (hP t s).symm) }⟩

section Rel

variable {Y : Type*} [TopologicalSpace Y] {Γ : Y → X}

/-- A concatenation of paths read through `Γ` is read through `Γ` pointwise. -/
theorem trans_rel {a b e : X} {a' b' e' : Y} {c₁ : Path a b} {c₂ : Path b e} {d₁ : Path a' b'}
    {d₂ : Path b' e'} (h₁ : ∀ s, c₁ s = Γ (d₁ s)) (h₂ : ∀ s, c₂ s = Γ (d₂ s)) :
    ∀ s, (c₁.trans c₂) s = Γ ((d₁.trans d₂) s) := by
  intro s
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact h₁ _
  · exact h₂ _

/-- A concatenation of paths of paths read through `Γ` is read through `Γ` pointwise. -/
theorem trans_rel₂ {a b : X} {a' b' : Y} {A B C : Path a b} {A' B' C' : Path a' b'}
    {P₁ : Path A B} {P₂ : Path B C} {Q₁ : Path A' B'} {Q₂ : Path B' C'}
    (h₁ : ∀ t s, P₁ t s = Γ (Q₁ t s)) (h₂ : ∀ t s, P₂ t s = Γ (Q₂ t s)) :
    ∀ t s, (P₁.trans P₂) t s = Γ ((Q₁.trans Q₂) t s) := by
  intro t s
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact h₁ _ s
  · exact h₂ _ s

/-- The associator path of paths read through `Γ` is read through `Γ` pointwise. -/
theorem assoc_rel {w x y z : X} {w' x' y' z' : Y} {p : Path w x} {q : Path x y} {r : Path y z}
    {p' : Path w' x'} {q' : Path x' y'} {r' : Path y' z'} (hp : ∀ s, p s = Γ (p' s))
    (hq : ∀ s, q s = Γ (q' s)) (hr : ∀ s, r s = Γ (r' s)) :
    ∀ t s, trackPath (transAssoc p q r) t s = Γ (trackPath (transAssoc p' q' r') t s) :=
  fun t s => trans_rel hp (trans_rel hq hr) (assocParam (t, s))

/-- The right unitor path of paths read through `Γ` is read through `Γ` pointwise. -/
theorem transRefl_rel {x y : X} {x' y' : Y} {p : Path x y} {p' : Path x' y'}
    (hp : ∀ s, p s = Γ (p' s)) :
    ∀ t s, trackPath (transRefl p) t s = Γ (trackPath (transRefl p') t s) :=
  fun t s => hp (transReflParam (t, s))

/-- The left unitor path of paths read through `Γ` is read through `Γ` pointwise. -/
theorem reflTrans_rel {x y : X} {x' y' : Y} {p : Path x y} {p' : Path x' y'}
    (hp : ∀ s, p s = Γ (p' s)) :
    ∀ t s, trackPath (reflTrans p) t s = Γ (trackPath (reflTrans p') t s) :=
  fun t s => hp (σ (transReflParam (t, σ s)))

/-- A left-whiskered path of paths read through `Γ` is read through `Γ` pointwise. -/
theorem whL_rel {x y z : X} {x' y' z' : Y} {γ : Path x y} {γ' : Path x' y'} {A B : Path y z}
    {A' B' : Path y' z'} {M : Path A B} {M' : Path A' B'} (hγ : ∀ s, γ s = Γ (γ' s))
    (hM : ∀ t s, M t s = Γ (M' t s)) :
    ∀ t s, M.map (whL γ).continuous t s = Γ (M'.map (whL γ').continuous t s) :=
  fun t => trans_rel hγ (hM t)

/-- A right-whiskered path of paths read through `Γ` is read through `Γ` pointwise. -/
theorem whR_rel {x y z : X} {x' y' z' : Y} {δ : Path y z} {δ' : Path y' z'} {A B : Path x y}
    {A' B' : Path x' y'} {M : Path A B} {M' : Path A' B'} (hδ : ∀ s, δ s = Γ (δ' s))
    (hM : ∀ t s, M t s = Γ (M' t s)) :
    ∀ t s, M.map (whR δ).continuous t s = Γ (M'.map (whR δ').continuous t s) :=
  fun t => trans_rel (hM t) hδ

end Rel

/-- The affine path from `a` to `b` in the interval. -/
def seg (a b : I) : Path a b where
  toFun s := ⟨a + (b - a) * s, by
    constructor <;> nlinarith [a.2.1, a.2.2, b.2.1, b.2.2, s.2.1, s.2.2]⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- The value of the affine path `seg a b` at `s`. -/
theorem coe_seg (a b s : I) : (seg a b s : ℝ) = a + (b - a) * s := rfl

/-- `s / 2` in the interval. -/
def half (s : I) : I := ⟨s / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩

/-- `1 / 2 + s / 2` in the interval. -/
def halfUp (s : I) : I := ⟨1 / 2 + s / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩

/-- A point of the interval. -/
def ipt (r : ℝ) (h : r ∈ I) : I := ⟨r, h⟩

/-- On its first half, `c.trans d` at `s / 2` is `c s`. -/
theorem trans_left {a b e : X} (c : Path a b) (d : Path b e) (s u : I) (hu : (u : ℝ) = s / 2) :
    (c.trans d) u = c s := by
  rw [Path.trans_apply, dif_pos (by rw [hu]; linarith [s.2.2])]
  exact congrArg c (Subtype.ext (by simp only [hu]; ring))

/-- On its second half, `c.trans d` at `1 / 2 + s / 2` is `d s`. -/
theorem trans_right {a b e : X} (c : Path a b) (d : Path b e) (s u : I)
    (hu : (u : ℝ) = 1 / 2 + s / 2) : (c.trans d) u = d s := by
  rw [Path.trans_apply]
  split_ifs with h
  · have hs : s = 0 := Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith [s.2.1])
    subst hs
    rw [Set.Icc.coe_zero] at hu
    exact (congrArg c (Subtype.ext (show 2 * (u : ℝ) = ((1 : I) : ℝ) by
      rw [Set.Icc.coe_one]; linarith))).trans (c.target.trans d.source.symm)
  · exact congrArg d (Subtype.ext (by simp only [hu]; ring))

/-- The path of paths underlying the left side of the pentagon. -/
def pentL {v w x y z : X} (γ : Path v w) (δ : Path w x) (ε : Path x y) (ζ : Path y z) :
    Path (((γ.trans δ).trans ε).trans ζ) (γ.trans (δ.trans (ε.trans ζ))) :=
  ((trackPath (transAssoc γ δ ε)).map (whR ζ).continuous).trans
    ((trackPath (transAssoc γ (δ.trans ε) ζ)).trans
      ((trackPath (transAssoc δ ε ζ)).map (whL γ).continuous))

/-- The path of paths underlying the right side of the pentagon. -/
def pentR {v w x y z : X} (γ : Path v w) (δ : Path w x) (ε : Path x y) (ζ : Path y z) :
    Path (((γ.trans δ).trans ε).trans ζ) (γ.trans (δ.trans (ε.trans ζ))) :=
  (trackPath (transAssoc (γ.trans δ) ε ζ)).trans (trackPath (transAssoc γ δ (ε.trans ζ)))

/-- The path of paths underlying the left side of the triangle. -/
def triL {x y z : X} (γ : Path x y) (δ : Path y z) :
    Path ((γ.trans (Path.refl y)).trans δ) (γ.trans δ) :=
  (trackPath (transAssoc γ (Path.refl y) δ)).trans
    ((trackPath (reflTrans δ)).map (whL γ).continuous)

/-- The path of paths underlying the right side of the triangle. -/
def triR {x y z : X} (γ : Path x y) (δ : Path y z) :
    Path ((γ.trans (Path.refl y)).trans δ) (γ.trans δ) :=
  (trackPath (transRefl γ)).map (whR δ).continuous

/-- The two sides of the pentagon are homotopic paths of paths. -/
theorem pentagon_homotopic {v w x y z : X} (γ : Path v w) (δ : Path w x) (ε : Path x y)
    (ζ : Path y z) : (pentL γ δ ε ζ).Homotopic (pentR γ δ ε ζ) := by
  set G := γ.trans (δ.trans (ε.trans ζ))
  let q2 := ipt (1 / 2) (by norm_num)
  let q3 := ipt (3 / 4) (by norm_num)
  let q4 := ipt (7 / 8) (by norm_num)
  have hγ : ∀ s, γ s = G (seg 0 q2 s) := fun s =>
    (trans_left _ _ s _ (by rw [coe_seg]; simp [q2, ipt]; ring)).symm
  have hδ : ∀ s, δ s = G (seg q2 q3 s) := fun s => by
    rw [trans_right _ _ (half s) _ (by rw [coe_seg]; simp [q2, q3, ipt, half]; ring),
      trans_left _ _ s _ rfl]
  have hε : ∀ s, ε s = G (seg q3 q4 s) := fun s => by
    rw [trans_right _ _ (halfUp (half s)) _
        (by rw [coe_seg]; simp [q3, q4, ipt, half, halfUp]; ring),
      trans_right _ _ (half s) _ rfl, trans_left _ _ s _ rfl]
  have hζ : ∀ s, ζ s = G (seg q4 1 s) := fun s => by
    rw [trans_right _ _ (halfUp (halfUp s)) _
        (by rw [coe_seg]; simp [q4, ipt, halfUp]; ring),
      trans_right _ _ (halfUp s) _ rfl, trans_right _ _ s _ rfl]
  exact homotopic_of_rel G.continuous
    (homotopic_unitInterval (pentL (seg 0 q2) (seg q2 q3) (seg q3 q4) (seg q4 1))
      (pentR (seg 0 q2) (seg q2 q3) (seg q3 q4) (seg q4 1))) _ _
    (trans_rel₂ (whR_rel hζ (assoc_rel hγ hδ hε))
      (trans_rel₂ (assoc_rel hγ (trans_rel hδ hε) hζ) (whL_rel hγ (assoc_rel hδ hε hζ))))
    (trans_rel₂ (assoc_rel (trans_rel hγ hδ) hε hζ) (assoc_rel hγ hδ (trans_rel hε hζ)))

/-- The two sides of the triangle are homotopic paths of paths. -/
theorem triangle_homotopic {x y z : X} (γ : Path x y) (δ : Path y z) :
    (triL γ δ).Homotopic (triR γ δ) := by
  set G := γ.trans δ
  let q2 := ipt (1 / 2) (by norm_num)
  have hγ : ∀ s, γ s = G (seg 0 q2 s) := fun s =>
    (trans_left _ _ s _ (by rw [coe_seg]; simp [q2, ipt]; ring)).symm
  have hy : ∀ s, (Path.refl y) s = G ((Path.refl q2) s) := fun s => by
    rw [Path.refl_apply, Path.refl_apply, trans_left _ _ 1 _ (by simp [q2, ipt]), γ.target]
  have hδ : ∀ s, δ s = G (seg q2 1 s) := fun s =>
    (trans_right _ _ s _ (by rw [coe_seg]; simp [q2, ipt]; ring)).symm
  exact homotopic_of_rel G.continuous
    (homotopic_unitInterval (triL (seg 0 q2) (seg q2 1)) (triR (seg 0 q2) (seg q2 1))) _ _
    (trans_rel₂ (assoc_rel hγ hy hδ) (whL_rel hγ (reflTrans_rel hδ)))
    (whR_rel hδ (transRefl_rel hγ))

end PathTwoTracks

end
