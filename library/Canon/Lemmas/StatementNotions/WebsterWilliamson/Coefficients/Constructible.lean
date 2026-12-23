import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ScalarExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Constructible

/-!
# Constructible sheaves with extended coefficients

Let `O` be an algebra over `A`. The restriction of scalars from `O` to `A` preserves constructible
sheaves. So does the extension of scalars, if `O` is finite and free as a module and has a Frobenius
form.

## Main results

* `WebsterWilliamson.Weil.IsConstructible.coextendScalars`
* `WebsterWilliamson.Weil.IsConstructible.restrictScalars`
-/

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack QuotientStack.LisseEtale

variable {A O : Type} [CommRing A] [CommRing O]

/-- The values of the functor `G` are the families of elements of a module. -/
structure IsPower (G : ModuleCat.{0} A ⥤ ModuleCat.{0} O) {ι : Type}
    (ev : ∀ (V : ModuleCat.{0} A) (_ : ι), G.obj V →+ V) : Prop where
  map {V W : ModuleCat.{0} A} (f : V ⟶ W) (i : ι) (s) : ev W i (G.map f s) = f (ev V i s)
  bijective (V : ModuleCat.{0} A) : Function.Bijective fun s i ↦ ev V i s
  smul_mem {V : ModuleCat.{0} A} (U : Submodule A V) (c : O) (s) (hs : ∀ i, ev V i s ∈ U) (i) :
    ev V i (c • s) ∈ U

namespace IsPower

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {G : ModuleCat.{0} A ⥤ ModuleCat.{0} O} {ι : Type} [Finite ι]
  {ev : ∀ (V : ModuleCat.{0} A) (_ : ι), G.obj V →+ V} (h : IsPower G ev)
  [(lisseEtaleTopology S F).HasSheafCompose G]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} A)} {p q : LisseEtale S F}

include h

/-- Finitely many sections that vanish near a point vanish on one étale neighbourhood. -/
theorem vanishesAt_iff {s : ((sheafCompose _ G).obj K).obj.obj (op p)} {P : PrimeSpectrum p.ring} :
    Weil.VanishesAt ((sheafCompose _ G).obj K) s P ↔
      ∀ i, Weil.VanishesAt K (ev (K.obj.obj (op p)) i s) P := by
  refine ⟨fun ⟨q, f, hf, hP, hs⟩ i ↦ ⟨q, f, hf, hP, (h.map (K.obj.map f.op) i s).symm.trans
    ((congrArg (ev _ i) hs).trans (map_zero _))⟩, fun hs ↦ ?_⟩
  have := Fintype.ofFinite ι
  obtain ⟨q, f, hf, hP, hq⟩ : ∃ (q : LisseEtale S F) (f : q ⟶ p), IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        ∀ i ∈ Finset.univ, K.obj.map f.op (ev (K.obj.obj (op p)) i s) = 0 := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => exact ⟨p, 𝟙 p, .id, ⟨P, rfl⟩, by simp⟩
    | insert i I _ ih =>
      obtain ⟨q, f, hf, ⟨Q, rfl⟩, hq⟩ := ih
      obtain ⟨q', f', hf', ⟨Q', hQ'⟩, hq'⟩ := hs i
      obtain ⟨r, g, g', T, hg, e, rfl, rfl⟩ := hf'.exists_pullback Q Q' hQ'.symm
      refine ⟨r, g ≫ f, hg.comp hf, ⟨T, rfl⟩, fun j hj ↦ ?_⟩
      obtain rfl | hj := Finset.mem_insert.1 hj
      · rw [e, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hq', map_zero]
      · rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hq j hj, map_zero]
  exact ⟨q, f, hf, hP, (h.bijective _).1 (funext fun i ↦ (h.map (K.obj.map f.op) i s).trans
    ((hq i (Finset.mem_univ i)).trans (map_zero _).symm))⟩

theorem isLocallyConstantOn {Z : Set (PrimeSpectrum p.ring)} (hK : Weil.IsLocallyConstantOn K Z) :
    Weil.IsLocallyConstantOn ((sheafCompose _ G).obj K) Z := fun P hP ↦ by
  obtain ⟨q, f, hf, hQ, V, hV, hq⟩ := hK P hP
  let V' : Submodule O (G.obj (K.obj.obj (op q))) :=
    { carrier := {s | ∀ i, ev _ i s ∈ V}
      add_mem' := fun hs ht i ↦ by rw [map_add]; exact V.add_mem (hs i) (ht i)
      zero_mem' := fun i ↦ by rw [map_zero]; exact V.zero_mem
      smul_mem' := fun c s hs ↦ h.smul_mem V c s hs }
  have hV' : Finite V' := .of_injective (fun (v : V') i ↦ (⟨ev _ i v, v.2 i⟩ : V)) fun v v' e ↦
    Subtype.ext ((h.bijective _).1 (funext fun i ↦ congr(($e i : K.obj.obj (op q)))))
  refine ⟨q, f, hf, hQ, V', hV', fun r g hg t T hT ↦ ?_⟩
  let t' : G.obj (K.obj.obj (op r)) := t
  have key (u : V') (i : ι) : ev (K.obj.obj (op r)) i (t' - G.map (K.obj.map g.op) u.1) =
      ev (K.obj.obj (op r)) i t - K.obj.map g.op (ev _ i u.1) := by
    rw [map_sub, h.map]
  choose v hv hv' using fun i ↦ hq r g hg (ev (K.obj.obj (op r)) i t) T hT
  obtain ⟨v₀, hv₀⟩ := (h.bijective (K.obj.obj (op q))).2 fun i ↦ v i
  have hv₁ (i) : ev _ i v₀ = v i := congrFun hv₀ i
  let w : V' := ⟨v₀, fun i ↦ by rw [hv₁]; exact (v i).2⟩
  refine ⟨w, h.vanishesAt_iff.2 fun i ↦ ?_, fun u hu ↦ ?_⟩
  · refine (congrArg (Weil.VanishesAt K · T) ((key w i).trans ?_)).mpr (hv i)
    exact congrArg (fun x ↦ ev (K.obj.obj (op r)) i t - K.obj.map g.op x) (hv₁ i)
  · refine Subtype.ext ((h.bijective _).1 (funext fun i ↦ ?_))
    have := hv' i ⟨ev _ i u.1, u.2 i⟩
      ((congrArg (Weil.VanishesAt K · T) (key u i)).mp (h.vanishesAt_iff.1 hu i))
    exact congr(($this : K.obj.obj (op q))).trans (hv₁ i).symm

theorem isInverseImage {f : p ⟶ q} (hK : ∀ {p q : LisseEtale S F} (f : p ⟶ q),
    Weil.IsInverseImage K f) : Weil.IsInverseImage ((sheafCompose _ G).obj K) f :=
  fun p q _ _ f _ _ _ T ↦ by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun t ↦ ?_, fun s hs ↦ h.vanishesAt_iff.2 fun i ↦ ((hK f).sections T).2 _ ?_⟩
  · obtain ⟨p', q', a, b, g, ha, hb, hT, e, h'⟩ : ∃ (p' q' : LisseEtale S F) (a : p' ⟶ p)
        (b : q' ⟶ q) (g : p' ⟶ q'), IsEtale a ∧ IsEtale b ∧
          T ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) ∧ a ≫ f = g ≫ b ∧
            ∀ i ∈ Finset.univ, ∃ s,
              K.obj.map a.op (ev (K.obj.obj (op p)) i t) = K.obj.map g.op s := by
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => exact ⟨p, q, 𝟙 p, 𝟙 q, f, .id, .id, ⟨T, rfl⟩, by simp, by simp⟩
      | insert i I _ ih =>
        obtain ⟨p', q', a, b, g, ha, hb, ⟨T', rfl⟩, e, h'⟩ := ih
        obtain ⟨p'', q'', a', b', g', s, ha', hb', ⟨T'', rfl⟩, e', h''⟩ :=
          ((hK g).sections T').1 (K.obj.map a.op (ev (K.obj.obj (op p)) i t))
        refine ⟨p'', q'', a' ≫ a, b' ≫ b, g', ha'.comp ha, hb'.comp hb, ⟨T'', rfl⟩, by
          rw [Category.assoc, e, reassoc_of% e'], fun j hj ↦ ?_⟩
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
        obtain rfl | hj := Finset.mem_insert.1 hj
        · exact ⟨s, h''⟩
        · obtain ⟨u, hu⟩ := h' j hj
          refine ⟨K.obj.map b'.op u, ?_⟩
          rw [hu, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
            ← Functor.map_comp, ← op_comp, ← op_comp, e']
    choose s hs using fun i ↦ h' i (Finset.mem_univ i)
    obtain ⟨s₀, hs₀⟩ := (h.bijective (K.obj.obj (op q'))).2 s
    refine ⟨p', q', a, b, g, s₀, ha, hb, hT, e, (h.bijective _).1 (funext fun i ↦ ?_)⟩
    exact (h.map (K.obj.map a.op) i t).trans ((hs i).trans ((congrArg (K.obj.map g.op)
      (congrFun hs₀ i)).symm.trans (h.map (K.obj.map g.op) i s₀).symm))
  · exact (congrArg (Weil.VanishesAt K · T) (h.map (K.obj.map f.op) i s)).mp
      (h.vanishesAt_iff.1 hs i)

theorem isConstructible {ℓ : ℕ} {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} A)}
    [(sheafCompose (lisseEtaleTopology S F) G).Additive]
    [PreservesFiniteColimits (sheafCompose (lisseEtaleTopology S F) G)]
    (hK : Weil.IsConstructible ℓ K) : Weil.IsConstructible ℓ (K ⋙ sheafCompose _ G) := fun m ↦ by
  obtain ⟨h₁, h₂, w, ⟨h₃⟩⟩ := hK m
  refine ⟨fun p Z hZ hZ' ↦ (h₁ p Z hZ hZ').imp fun _ hU ↦
    ⟨hU.1, hU.2.1, h.isLocallyConstantOn hU.2.2⟩, fun f ↦ h.isInverseImage h₂, ?_⟩
  let T := sheafCompose (lisseEtaleTopology S F) G
  have e : ℓ ^ m • 𝟙 (T.obj (K.obj (op (m + 1)))) = T.map (ℓ ^ m • 𝟙 _) := by
    rw [T.map_nsmul, T.map_id]
  change ∃ h : (ℓ ^ m • 𝟙 (T.obj (K.obj (op (m + 1))))) ≫ T.map (K.map (homOfLE m.le_succ).op) = 0,
    Nonempty (IsColimit (CokernelCofork.ofπ _ h))
  rw [e]
  exact ⟨(T.map_comp _ _).symm.trans ((congrArg T.map w).trans (T.map_zero _ _)),
    ⟨CokernelCofork.mapIsColimit _ h₃ T⟩⟩

end IsPower

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ}

variable (A O) [Algebra A O]

/-- The restriction of scalars of a constructible system is constructible. -/
theorem Weil.IsConstructible.restrictScalars
    {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} O)} (hK : Weil.IsConstructible ℓ K) :
    Weil.IsConstructible ℓ
      (K ⋙ sheafCompose _ (ModuleCat.restrictScalars.{0} (algebraMap A O))) := by
  let adj := sheafComposeAdjunction (lisseEtaleTopology S F)
    (ModuleCat.restrictCoextendScalarsAdj.{0, 0, 0} (algebraMap A O))
  have := adj.leftAdjoint_preservesColimits
  have : (sheafCompose (lisseEtaleTopology S F)
    (ModuleCat.restrictScalars.{0} (algebraMap A O))).Additive := ⟨rfl⟩
  let ev (V : ModuleCat.{0} O) (_ : Unit) :
      (ModuleCat.restrictScalars (algebraMap A O)).obj V →+ V := .id V
  exact IsPower.isConstructible (ev := ev) ⟨fun _ _ _ ↦ rfl,
    fun _ ↦ (Equiv.funUnique Unit _).symm.bijective,
    fun V c _ hs i ↦ V.smul_mem (algebraMap A O c) (hs i)⟩ hK

/-- The restriction of scalars of a constructible sheaf is constructible. -/
theorem Charts.IsConstructible.scalarRestriction {M : WeilSheaf S F O} (hM : IsConstructible ℓ M) :
    IsConstructible ℓ ((QuotientStack.scalarRestriction S F A O).obj M) :=
  Weil.IsConstructible.restrictScalars A O hM

variable [Module.Free A O] [Module.Finite A O] [HasFrobeniusForm A O]

/-- The extension of scalars of a constructible system is constructible. -/
theorem Weil.IsConstructible.coextendScalars
    {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} A)} (hK : Weil.IsConstructible ℓ K) :
    Weil.IsConstructible ℓ
      (K ⋙ sheafCompose _ (ModuleCat.coextendScalars.{0, 0, 0} (algebraMap A O))) := by
  let b := (Module.Free.chooseBasis A O).map (scalarModuleEquiv A O).symm
  let e (V : ModuleCat.{0} A) := ModuleCat.CoextendScalars.equiv (algebraMap A O) V
  let ev (V : ModuleCat.{0} A) (i : Module.Free.ChooseBasisIndex A O) :
      (ModuleCat.coextendScalars (algebraMap A O)).obj V →+ V :=
    { toFun s := e V s (b i)
      map_zero' := rfl
      map_add' _ _ := rfl }
  let adj := sheafComposeAdjunction (lisseEtaleTopology S F) (coextendRestrictScalarsAdj.{0} A O)
  have := adj.leftAdjoint_preservesColimits
  have : (sheafCompose (lisseEtaleTopology S F)
    (ModuleCat.coextendScalars.{0, 0, 0} (algebraMap A O))).Additive := ⟨rfl⟩
  refine IsPower.isConstructible (ev := ev) ⟨fun f i s ↦ rfl,
    fun V ↦ (b.constr A).symm.bijective.comp (e V).bijective, fun {V} U c s hs i ↦ ?_⟩ hK
  have h : ⊤ ≤ U.comap (e V s) := b.span_eq ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hs)
  exact h trivial

/-- The extension of scalars of a constructible sheaf is constructible. -/
theorem Charts.IsConstructible.scalarExtension {M : WeilSheaf S F A} (hM : IsConstructible ℓ M) :
    IsConstructible ℓ ((QuotientStack.scalarExtension S F A O).obj M) :=
  Weil.IsConstructible.coextendScalars A O hM

end WebsterWilliamson
