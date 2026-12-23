import Canon.Lemmas.Supergeometry.DomainMaps

/-!
# Superdomains over superdomains of one dimension less

An open set of `ℝ^{p+1}` over an open set `W` of `ℝ^p`, with an odd coordinate more than `W^{p|q}`,
is an open part of the product of `W^{p|q}` with `ℝ^{1|1}`.

## Main results

* `Supermanifold.existsUnique_hom_domainProj`: morphisms to it are given by a morphism to `W^{p|q}`,
  an even and an odd function.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint)

theorem Hom.onGlobal_eq_iff {M N : Supermanifold.{u}} (g : Hom M N) {a : N.functions ⊤}
    {b : M.functions ⊤} : g.onGlobal a = b ↔ g.pullback ⊤ a = M.restrict le_top b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact ((M.restrict_refl _ _).symm.trans (M.restrict_restrict _ _ _).symm).trans
      (congrArg (M.restrict le_top) h)
  · exact (congrArg (M.restrict _) h).trans ((M.restrict_restrict _ _ _).trans
      (M.restrict_refl _ _))

/-- The coordinates of a point of `ℝ^{p+1}` without the last one. -/
def initial {p : ℕ} (x : EuclideanSpace ℝ (Fin (p + 1))) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i => x i.castSucc

/-- The first coordinates and the last one. -/
def initialLast (p : ℕ) :
    EuclideanSpace ℝ (Fin (p + 1)) ≃ₜ EuclideanSpace ℝ (Fin p) × ℝ where
  toFun x := (initial x, x (Fin.last p))
  invFun x := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) x.1 x.2)
  left_inv x := by
    refine WithLp.ofLp_injective 2 (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [initial]
  right_inv x := by
    refine Prod.ext (WithLp.ofLp_injective 2 (funext fun i => ?_)) ?_ <;> simp [initial]
  continuous_toFun := by
    unfold initial
    fun_prop
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp
    (Continuous.finSnoc ((PiLp.continuous_ofLp 2 _).comp continuous_fst) continuous_snd)

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
  {V : Opens (EuclideanSpace ℝ (Fin (p + 1)))}

/-- The projection that forgets the last coordinates. -/
def domainProj (q : ℕ) (h : ∀ x ∈ V, initial x ∈ W) :
    Hom (superDomain (p + 1) (q + 1) V) (superDomain p q W) :=
  toDomain (fun i => evenCoordinate i.castSucc) (fun j => oddCoordinate j.castSucc)
    (fun _ => parity_evenCoordinate _) (fun _ => parity_oddCoordinate _)
    fun x => ⟨initial x.1.1, h _ x.1.2, fun i => evalAt_evenCoordinate x i.castSucc⟩

theorem domainProj_apply (h : ∀ x ∈ V, initial x ∈ W) (x : V) :
    (domainProj q h x).1 = initial x.1 := by
  refine WithLp.ofLp_injective 2 (funext fun i => ?_)
  refine (toDomain_apply (T := superDomain (p + 1) (q + 1) V) (W := W) _ _ _ _ _ x i).trans ?_
  exact evalAt_evenCoordinate (q := q + 1) (V := ⊤) ⟨x, trivial⟩ i.castSucc

/-- The projection and the last coordinate are an open embedding. -/
theorem isOpenEmbedding_domainProj (h : ∀ x ∈ V, initial x ∈ W) :
    IsOpenEmbedding fun x : V => (domainProj q h x, x.1 (Fin.last p)) := by
  refine IsOpenEmbedding.of_comp _ (W.2.isOpenEmbedding_subtypeVal.prodMap .id) ?_
  refine (congrArg IsOpenEmbedding (funext fun x => ?_)).mpr
    ((initialLast p).isOpenEmbedding.comp V.2.isOpenEmbedding_subtypeVal)
  exact Prod.ext (domainProj_apply h x) rfl

/-- Morphisms to a superdomain over a superdomain of one dimension less are given by the morphism to
the latter and the last coordinates. -/
theorem existsUnique_hom_domainProj (h : ∀ x ∈ V, initial x ∈ W) {T : Supermanifold.{0}}
    (f : Hom T (superDomain p q W)) (m : LinePoint (T.functions ⊤)) (hm : ∀ t : (⊤ : Opens T.space),
      ∃ x : V, domainProj q h x = f t.1 ∧ x.1 (Fin.last p) = T.evalAt t m.time) :
    ∃! g : Hom T (superDomain (p + 1) (q + 1) V), (domainProj q h).comp g = f ∧
      g.onGlobal (evenCoordinate (Fin.last p)) = m.time ∧
        g.onGlobal (oddCoordinate (Fin.last q)) = m.odd := by
  have hX (i : Fin (p + 1)) : (T.functions ⊤).parity (Fin.snoc (α := fun _ => T.functions ⊤)
      (fun i => f.onGlobal (evenCoordinate i)) m.time i) = Fin.snoc (α := fun _ => T.functions ⊤)
        (fun i => f.onGlobal (evenCoordinate i)) m.time i := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using m.parity_time
    · simpa using (f.onGlobal.map_parity _).symm.trans
        (congrArg f.onGlobal (parity_evenCoordinate i))
  have hΘ (j : Fin (q + 1)) : (T.functions ⊤).parity (Fin.snoc (α := fun _ => T.functions ⊤)
      (fun j => f.onGlobal (oddCoordinate j)) m.odd j) = -Fin.snoc (α := fun _ => T.functions ⊤)
        (fun j => f.onGlobal (oddCoordinate j)) m.odd j := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using m.parity_odd
    · simpa using (f.onGlobal.map_parity _).symm.trans
        ((congrArg f.onGlobal (parity_oddCoordinate j)).trans (map_neg _ _))
  obtain ⟨g, hg, hu⟩ := existsUnique_hom T _ _ hX hΘ (W := V) fun t => by
    obtain ⟨x, hx, hx'⟩ := hm t
    refine ⟨x.1, x.2, Fin.lastCases ?_ fun i => ?_⟩
    · simpa using hx'.symm
    · rw [Fin.snoc_castSucc]
      refine (evalAt_onGlobal_evenCoordinate f i t.1).trans ?_
      rw [← hx]
      exact congrArg (fun z : EuclideanSpace ℝ (Fin p) => z i) (domainProj_apply h x)
  refine ⟨g, ⟨hom_ext_coordinates (fun i => ?_) fun j => ?_, ?_, ?_⟩, fun g' ⟨h₁, h₂, h₃⟩ =>
    hu g' ⟨Fin.lastCases ?_ fun i => ?_, Fin.lastCases ?_ fun j => ?_⟩⟩
  · rw [onGlobal_comp, domainProj, toDomain_evenCoordinate, hg.1, Fin.snoc_castSucc]
  · rw [onGlobal_comp, domainProj, toDomain_oddCoordinate, hg.2, Fin.snoc_castSucc]
  · rw [hg.1, Fin.snoc_last]
  · rw [hg.2, Fin.snoc_last]
  · rw [h₂, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, ← h₁, onGlobal_comp, domainProj, toDomain_evenCoordinate]
  · rw [h₃, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, ← h₁, onGlobal_comp, domainProj, toDomain_oddCoordinate]

end Supermanifold

end
