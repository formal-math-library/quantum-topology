import Canon.Lemmas.FundamentalGroup.FreeLoopReparam
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreClass
import Canon.Lemmas.TopManifold.Basic
import Canon.Published3.Seifert.FibreClass

/-!
# The fibres of a Seifert fibration as closed curves

The proofs parametrise the tubes of a Seifert fibration by the open solid torus `ℂ × S¹`, the
official definitions by the closed one.  The fibres through corresponding points are the same closed
curves.  For a space without boundary, the classes of the regular fibres agree as well: the proofs
take the class of `q` turns round a tube of type `(p, q)` through the base point, the official
definition takes a regular fibre anywhere and joins it to the base point.

## Main results

* `Published3.Links.RegularFibre.fibreLoop_discCoord`
* `Published3.Links.RegularFibre.isFibreClass_iff`
-/

open Set Metric FundamentalGroup Manifold3 SeifertFibration NormalSurfaces.SeifertClass

namespace Published3.Links.RegularFibre

/-- **The fibres of a fibred solid torus agree**: the coordinates `ℂ × S¹` of the open solid torus
carry the orbit through a point to the fibre through its image. -/
theorem fibreLoop_discCoord (p : ℤ) (q : ℕ) (a : ℂ × Circle) (θ : Circle) :
    Seifert.fibreLoop p q (FibredTube.discCoord a) θ = FibredTube.discCoord (orbit p q a θ) :=
  FibredTube.solidTorusAct_discCoord p q θ a

/-- The fibre through a point of the closed solid torus is its orbit in `ℂ × S¹`. -/
theorem coe_fibreLoop (p : ℤ) (q : ℕ) (x : closedBall (0 : ℂ) 1 × Circle) (θ : Circle) :
    ((Seifert.fibreLoop p q x θ).1.1, (Seifert.fibreLoop p q x θ).2) =
      orbit p q (x.1.1, x.2) θ :=
  Prod.ext rfl (congrArg (· * x.2) (zpow_natCast θ q))

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {x : M}

/-- A tube without twist can be moved along its disc. -/
private theorem isTube_translate {φ : ℂ × Circle → M} (h : S.IsTube 0 1 φ) (c : ℂ) :
    S.IsTube 0 1 fun a => φ (a.1 + c, a.2) where
  isOpenEmbedding := h.isOpenEmbedding.comp
    ((Homeomorph.addRight c).prodCongr (Homeomorph.refl _)).isOpenEmbedding
  isCoprime := h.isCoprime
  ne_zero := h.ne_zero
  rel_iff a x := (h.rel_iff _ x).trans (by simp [tubeAct])

/-- The fibre of a tube through one of its points is the image of the orbit. -/
private theorem range_orbit {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M} (h : S.IsTube p q φ)
    (a : ℂ × Circle) : range ((tubeMap h).comp (orbit p q a)) = {y | S.fibres (φ a) y} :=
  Set.ext fun y => ((h.rel_iff a y).trans (exists_congr fun _ => eq_comm)).symm

/-- The turns round a tube represent its fibres. -/
private theorem representsLoop_orbit {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M} (h : S.IsTube p q φ)
    {a : ℂ × Circle} (ha : φ a = x) (b : ℂ × Circle) :
    RepresentsLoop (mapOfEq (tubeMap h) ha (turn a ^ q)) ((tubeMap h).comp (orbit p q b)) := by
  have h₁ : RepresentsLoop (Circle.positiveGenerator 1) (ContinuousMap.id Circle) :=
    (Circle.representsLoop_iff _ _).2 (by
      rw [Circle.fundamentalGroupEquiv_positiveGenerator, Circle.degree_id])
  have h₂ := (h₁.map_of_eq (orbit p q b) orbit_one).map_of_eq (tubeMap h) rfl
  rw [mapOfEq_orbit] at h₂
  let c : Path a b := (Path.segment a.1 b.1).prod (PathConnectedSpace.somePath a.2 b.2)
  have h₃ := mulEquivOfPath_tube h ha rfl c ((c.map h.isOpenEmbedding.continuous).cast ha.symm rfl)
    fun _ => rfl
  exact (representsLoop_mulEquivOfPath_iff _).1 (h₃ ▸ h₂)

/-- The inverse of a class of a regular fibre is one. -/
private theorem isRegularFibreClass_inv {d : FundamentalGroup M x}
    (hd : Seifert.IsRegularFibreClass S d) : Seifert.IsRegularFibreClass S d⁻¹ := by
  obtain ⟨V, γ, hV, hγ, hr, h⟩ := hd
  refine ⟨V, γ.comp ⟨_, continuous_inv⟩, hV, hγ.comp inv_injective, ?_, h.inv fun _ => rfl⟩
  rw [← hr]
  exact inv_surjective.range_comp γ

/-- **The classes of the regular fibres agree** in a space without boundary. -/
theorem isFibreClass_iff (hM : TopManifold.boundary 3 M = ∅) {d : FundamentalGroup M x} :
    IsFibreClass S d ↔ Seifert.IsRegularFibreClass S d := by
  have := S.t2Space
  constructor
  · rintro ⟨p, q, φ, h, a, ha, hd⟩
    -- the fibre through a point off the core
    let b : ℂ × Circle := (1, 1)
    obtain ⟨ψ, hψ, -, ⟨c, rfl⟩, hc⟩ := h.mem_regularPart_of_ne_zero (a := b) one_ne_zero
    let V := (isTube_translate hψ c.1).toFibredTube one_pos
    have hV : V.core = {y | S.fibres (φ b) y} := by
      have e : V.toFun (⟨0, mem_closedBall_self zero_le_one⟩, c.2) = ψ c :=
        congrArg ψ (Prod.ext (by simp) rfl)
      rw [V.core_eq c.2, e]
      have hcb : S.fibres (ψ c) (φ b) := S.fibreMk_eq_iff.1 hc
      exact Set.ext fun y => ⟨S.fibres.trans (S.fibres.symm hcb), S.fibres.trans hcb⟩
    have key : Seifert.IsRegularFibreClass S (mapOfEq (tubeMap h) ha (turn a ^ q)) :=
      ⟨V, _, rfl, h.isOpenEmbedding.injective.comp (injective_orbit h.isCoprime one_ne_zero),
        (range_orbit h b).trans hV.symm, representsLoop_orbit h ha b⟩
    rcases hd with rfl | hd
    · exact key
    · rw [← inv_inv d, hd]
      exact isRegularFibreClass_inv key
  · rintro ⟨V, γ, hV, hγ, hr, hd⟩
    have hM' : TopManifold.IsTopologicalManifold 3 M := by
      obtain ⟨h₁, h₂, h₃, -⟩ := S.isOrientableManifold
      exact TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.2 ⟨h₂, h₁, ⟨h₃⟩⟩
    choose e he using hM'.boundary_eq_empty_iff.1 hM
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M := ⟨univ, e, he, fun _ => mem_univ _⟩
    have h := V.isTube_openTube
    let γ' := (tubeMap h).comp (orbit V.p V.α (0, 1))
    have hγ' : Function.Injective γ' := h.isOpenEmbedding.injective.comp fun θ η e => by
      simpa [orbit, tubeAct, hV] using congrArg Prod.snd e
    have hr' : range γ = range γ' := by
      rw [hr, range_orbit, V.openTube_zero_one, V.core_eq_fibre_centre]
    have key : ∀ g : FundamentalGroup M x, RepresentsLoop g γ' → IsFibreClass S g := by
      rintro g ⟨Γ, hΓ⟩
      rw [← fundamentalGroupMulEquivOfPath_symm_apply Γ g, hΓ]
      have hc : circleClass γ' = mapOfEq γ' rfl (Circle.positiveGenerator 1) := by
        rw [← Circle.eq_positiveGenerator Circle.fundamentalGroupEquiv_circleClass_id]
        exact (mapOfEq_rfl γ' (circleClass (.id _))).symm
      exact (hc ▸ isFibreClass_orbit h (congrArg _ orbit_one).symm).mulEquivOfPath hM _
    rcases hd.of_range_eq hγ hγ' hr' with h' | h'
    · exact key _ h'
    · exact inv_inv d ▸ (key _ h').inv

end Published3.Links.RegularFibre
